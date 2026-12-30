import Std

/-! Arithmetic and order lemmas for the all-rotation algorithm in optimal.md.
    The combinatorial hypotheses and the data structures are handled there. -/

namespace BBWTOptimal

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

theorem logMono {x y : Nat} (hx : x > 0) (h : x ≤ y) : x.log2 ≤ y.log2 := by
  apply Classical.byContradiction
  intro ht
  have t := (Nat.log2_lt (n := y) (k := x.log2) (by omega)).mp (by omega)
  have := Nat.log2_self_le (n := x) (by omega)
  omega

theorem dropLog {x y : Nat} (hy : y > 0) (h : y * 2 ≤ x) :
    y.log2 + 1 ≤ x.log2 := by
  apply Classical.byContradiction
  intro ht
  have t := (Nat.log2_lt (n := x) (k := y.log2 + 1) (by omega)).mp (by omega)
  rw [Nat.pow_succ] at t
  have := Nat.log2_self_le (n := y) (by omega)
  omega

/-- Sum one step of the left-extension argument over indexed endpoints. -/
theorem step (old new debit : Nat → Nat) (k : Nat)
    (h : ∀ i < k, 0 < new i ∧ new i ≤ old i ∧ debit i ≤ 1 ∧
                   (debit i = 1 → new i * 2 ≤ old i)) :
    total debit k + total (fun i => (new i).log2) k ≤
      total (fun i => (old i).log2) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    obtain ⟨hp, hl, hd, hc⟩ := h k (by omega)
    simp only [total]
    by_cases hz : debit k = 1
    · have := dropLog hp (hc hz)
      omega
    · have := logMono hp hl
      omega

theorem same (n v : Nat) : total (fun _ => v) n = n*v := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.succ_mul]

/-- At each depth, index contexts by the endpoint of the matched letters.
    'mass' is the size of that context class. A nonmodal left extension
    has at most half the mass. Minimized prediction loss cannot increase
    under right refinement (which may permute the endpoint indices). -/
theorem minority (n d : Nat) (mass miss : Nat → Nat → Nat)
    (initial : mass 0 = fun _ => n)
    (shrink : ∀ j, ∀ i < n, 0 < mass (j+1) i ∧ mass (j+1) i ≤ mass j i ∧
              miss j i ≤ 1 ∧ (miss j i = 1 → mass (j+1) i * 2 ≤ mass j i))
    (refineLoss : ∀ j, total (miss (j+1)) n ≤ total (miss j) n) :
    (d+1) * total (miss d) n ≤ n * n.log2 := by
  suffices (d+1) * total (miss d) n + total (fun i => (mass (d+1) i).log2) n ≤
      n * n.log2 by omega
  induction d with
  | zero =>
    have h := step (mass 0) (mass 1) (miss 0) n (shrink 0)
    rw [initial, same] at h
    simpa using h
  | succ d ih =>
    have h := step (mass (d+1)) (mass (d+1+1)) (miss (d+1)) n (shrink (d+1))
    have m := Nat.mul_le_mul_left (d+1) (refineLoss d)
    rw [Nat.succ_mul]
    omega

/-- A sorted block uses its upper median as default. Any other individual
    color has at most half the entries. -/
theorem medianCost (n mode chosen : Nat) (h : chosen = mode ∨ 2*mode ≤ n) :
    n - chosen ≤ 2*(n-mode) := by omega

/-- The order on keys is preserved by adding the same prefix. -/
theorem prependChain {α : Type} (le : α → α → Prop) (add : α → α)
    (pres : ∀ x y, le x y → le (add x) (add y)) (keys : Nat → α)
    (recurr : ∀ i, keys (i+1) = add (keys i)) (first : le (keys 0) (keys 1)) :
    ∀ i, le (keys i) (keys (i+1)) := by
  intro i
  induction i with
  | zero => exact first
  | succ k ih =>
    have h := pres _ _ ih
    rw [← recurr, ← recurr] at h
    exact h

#print axioms minority
#print axioms medianCost
#print axioms prependChain

end BBWTOptimal
