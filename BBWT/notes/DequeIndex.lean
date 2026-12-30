import Std

/-! Local correctness and resource arguments for deque-index.md.
    The code uses per-position equality names, periodic keys and weighted
    selection. Here keys can be replaced by their nonnegative order ranks. -/
namespace DequeIndex

-- A job still running less than p operations after the triggering insertion
-- lies within p of the same end. This also covers intervening deletions.
theorem edge {gap : Nat → Nat} {t p : Nat}
    (init : gap 0 = 0) (young : t < p)
    (step : ∀ i < t, gap (i+1) ≤ gap i + 1) : gap t < p := by
  suffices gap t ≤ t by omega
  clear young
  induction t with
  | zero => omega
  | succ t ih =>
    have := ih (fun i hi => step i (by omega))
    have := step t (by omega)
    omega

-- One job per side and size can still be active.
theorem unique {d e p : Nat} (a : d < p) (b : e < p)
    (disjoint : d = e ∨ d+p ≤ e ∨ e+p ≤ d) : d = e := by omega

-- For a tested midpoint rank q and pivot u, a removed candidate cannot
-- improve the saved lower or upper neighbor of the unknown rank k.
theorem pruneLow (v : Nat → Nat) (m u k : Nat) (yes : u ≤ k) (cut : v m ≤ u)
    (sorted : ∀ i ≤ m, v i ≤ v m) :
    ∀ i ≤ m, v i ≤ u ∧ v i ≤ k := by
  intro i hi
  have := sorted i hi
  omega

theorem pruneHigh (v : Nat → Nat) (m u k n : Nat) (no : k < u) (cut : u ≤ v m)
    (sorted : ∀ i, m ≤ i → i < n → v m ≤ v i) :
    ∀ i, m ≤ i → i < n → u ≤ v i ∧ k < v i := by
  intro i lo hi
  have := sorted i lo hi
  omega

-- Each affected list loses through its midpoint, in one direction or the other.
structure Batch where
  n : Nat
  chosen : Bool
  discardLow : Bool

def Batch.left (b : Batch) : Nat :=
  if b.chosen then
    if b.discardLow then b.n - (b.n/2+1) else b.n/2
  else b.n

def Batch.weight (b : Batch) : Nat := if b.chosen then b.n else 0

def mass (f : Batch → Nat) : List Batch → Nat
  | [] => 0
  | b :: t => f b + mass f t

theorem saved (l : List Batch) :
    2 * mass Batch.left l + mass Batch.weight l ≤ 2 * mass Batch.n l := by
  induction l with
  | nil => simp [mass]
  | cons b t ih =>
    simp only [mass, Batch.left, Batch.weight]
    split <;> try split <;> omega
    all_goals omega

theorem shrink (l : List Batch) (median : mass Batch.n l ≤ 2 * mass Batch.weight l) :
    4 * mass Batch.left l ≤ 3 * mass Batch.n l := by
  have := saved l
  omega

-- A row of key r and label c' corresponds by rotation to key c'r.
-- 'extension' counts the rows below cK and 'bucket' the rows with c'<c.
abbrev Row := Nat × Nat

def extension (c k : Nat) : List Row → Nat
  | [] => 0
  | (a,r) :: t => (if a < c ∨ (a = c ∧ r < k) then 1 else 0) + extension c k t

def bucket (c : Nat) : List Row → Nat
  | [] => 0
  | (a,_) :: t => (if a < c then 1 else 0) + bucket c t

def before (c k : Nat) : List Row → Nat
  | [] => 0
  | (a,r) :: t => (if a = c ∧ r < k then 1 else 0) + before c k t

theorem rank (c k : Nat) (l : List Row) :
    extension c k l = bucket c l + before c k l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨a,r⟩
    simp only [extension, bucket, before, ih]
    repeat' first | split | omega

#print axioms edge
#print axioms unique
#print axioms pruneLow
#print axioms pruneHigh
#print axioms shrink
#print axioms rank
end DequeIndex
