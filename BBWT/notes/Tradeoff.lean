import Std

/-! Local order and selection lemmas for tradeoff.md. A natural number
models the rank of a string in the finite set of comparisons at hand. -/
namespace BBWTTradeoff

def before (a u b v : Nat) : Prop := a < b ∨ (a = b ∧ u < v)

-- If phase a is the phase at the factor end and c is the phase at the
-- first mismatch of the probe, the shift is unique.
theorem phase (p a c : Nat) (ha : a < p) (hc : c < p) :
    ∃ k : Nat, (k ∈ [c, c+p] ∧ a ≤ k ∧ k < a+p) ∧
      ∀ j : Nat, (j ∈ [c, c+p] ∧ a ≤ j ∧ j < a+p) → j = k := by
  by_cases h : a ≤ c
  · refine ⟨c, ?_, ?_⟩
    · simp
      omega
    · intro k hk
      simp at hk
      omega
  · refine ⟨c+p, ?_, ?_⟩
    · simp
      omega
    · intro k hk
      simp at hk
      omega

-- Shift both comparison endpoints into query-independent coordinates.
theorem shift (a low high c u v q : Nat) (h : a ≤ c) :
    ((¬before (c-a) q low u) ∧ before (c-a) q high v) ↔
    ((¬before c q (low+a) u) ∧ before c q (high+a) v) := by
  unfold before
  omega

theorem ordering (a b c high high' u v : Nat)
    (ha : c ≤ high+a) (hb : c ≤ high'+b) :
    before (high+a-c) u (high'+b-c) v ↔ before (high+a) u (high'+b) v := by
  unfold before
  omega

-- A row has three ranks: local suffix, interval suffix, periodic key.
structure Row where
  loc : Nat
  raw : Nat
  key : Nat
  grows : loc ≤ raw
  rises : raw < key

def count (P : Row → Prop) [DecidablePred P] : List Row → Nat
  | [] => 0
  | r :: rs => (if P r then 1 else 0)+count P rs

theorem excess (rs : List Row) (x : Nat) :
    count (fun r => r.loc ≤ x ∧ x < r.key) rs =
    count (fun r => r.raw ≤ x ∧ x < r.key) rs +
    count (fun r => r.loc ≤ x ∧ x < r.raw) rs := by
  induction rs with
  | nil => simp [count]
  | cons r rs ih =>
    have hr := r.rises
    have hg := r.grows
    simp only [count, ih]
    split <;> split <;> split <;> omega

-- If x is the last ordinary suffix below the selected key, even the
-- inclusive rank at that key is recovered from the unfiltered lists.
theorem select (rs : List Row) (x k : Nat) (lt : x < k)
    (gap : ∀ r ∈ rs, r.raw < k → r.raw ≤ x)
    (disjoint : ∀ r ∈ rs, x ≠ r.key) :
    count (fun r => r.key ≤ k) rs =
      count (fun r => r.key < x) rs +
      count (fun r => r.loc ≤ x ∧ x < r.key ∧ r.key ≤ k) rs := by
  induction rs with
  | nil => simp [count]
  | cons r rs ih =>
    have h := ih (fun s hs => gap s (by simp [hs])) (fun s hs => disjoint s (by simp [hs]))
    have g := gap r (by simp)
    have ne := disjoint r (by simp)
    have hr := r.rises
    have hg := r.grows
    simp only [count, h]
    split <;> split <;> split <;> omega

-- Spell n letters of an arbitrary reference followed by a tail. This
-- models comparison through the exit, using any sufficient finite depth.
def spell (p : Nat → Nat) : Nat → List Nat → List Nat
  | 0, x => x
  | n+1, x => p 0 :: spell (fun i => p (i+1)) n x

def low (c : Nat) : List Nat → Prop
  | [] => True
  | a::_ => a < c

def lex : List Nat → List Nat → Prop
  | [], [] => False
  | [], _::_ => True
  | _::_, [] => False
  | a::x, b::y => a < b ∨ (a = b ∧ lex x y)

-- Earlier exits sort first only when both tails leave below the reference.
theorem lowOrder (p : Nat → Nat) (n m : Nat) (x y : List Nat)
    (hx : low (p n) x) (hy : low (p m) y) :
    lex (spell p n x) (spell p m y) ↔ n < m ∨ (n = m ∧ lex x y) := by
  induction n generalizing p m with
  | zero =>
    cases m with
    | zero => simp [spell]
    | succ m =>
      cases x with
      | nil => simp [spell, lex]
      | cons a t =>
        change a < p 0 at hx
        simp [spell, lex, hx]
  | succ n ih =>
    cases m with
    | zero =>
      cases y with
      | nil => simp [spell, lex]
      | cons b t =>
        change b < p 0 at hy
        simp [spell, lex, Nat.ne_of_gt hy, Nat.not_lt_of_ge (Nat.le_of_lt hy)]
    | succ m =>
      have h := ih (fun i => p (i+1)) m hx hy
      simp only [spell, lex, Nat.lt_irrefl, false_or, true_and, Nat.succ_lt_succ_iff,
                 Nat.succ.injEq, h]

-- Reject a probe leaving above the reference at any position.
theorem rejectHigh (p : Nat → Nat) (n m a : Nat) (x y : List Nat)
    (hx : p n < a) (hy : low (p m) y) :
    ¬lex (spell p n (a::x)) (spell p m y) := by
  induction n generalizing p m with
  | zero =>
    cases m with
    | zero =>
      cases y with
      | nil => simp [spell, lex]
      | cons b t =>
        change b < p 0 at hy
        have h := Nat.lt_trans hy hx
        simp [spell, lex, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
    | succ m =>
      simp [spell, lex, Nat.ne_of_gt hx, Nat.not_lt_of_ge (Nat.le_of_lt hx)]
  | succ n ih =>
    cases m with
    | zero =>
      cases y with
      | nil => simp [spell, lex]
      | cons b t =>
        change b < p 0 at hy
        simp [spell, lex, Nat.ne_of_gt hy, Nat.not_lt_of_ge (Nat.le_of_lt hy)]
    | succ m =>
      have h := ih (fun i => p (i+1)) m hx hy
      simp [spell, lex, h]

#print axioms lowOrder
#print axioms rejectHigh
#print axioms phase
#print axioms shift
#print axioms ordering
#print axioms excess
#print axioms select
end BBWTTradeoff
