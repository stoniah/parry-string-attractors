import Std

/-! Finite order calculations for cut-index.md. Natural numbers model ranks
in the joint order of suffixes, periodic keys and probes. -/
namespace CutIndex

structure Row where
  raw : Nat
  key : Nat
  weight : Nat
  rises : raw < key

def mass (p : Row → Prop) [DecidablePred p] : List Row → Nat
  | [] => 0
  | r :: rs => (if p r then r.weight else 0) + mass p rs

-- Cut at x, including suffixes equal to x. q is any probe strictly
-- above x with no finite suffix strictly between x and q.
theorem correction (rows : List Row) (x q : Nat) (lt : x < q)
    (gap : ∀ r ∈ rows, r.raw < q → r.raw ≤ x) :
    mass (fun r => r.raw ≤ x) rows =
      mass (fun r => r.key < q) rows +
      mass (fun r => r.raw ≤ x ∧ x < r.key ∧ q ≤ r.key) rows := by
  induction rows with
  | nil => simp [mass]
  | cons r rs ih =>
    have h := ih (fun s hs => gap s (by simp [hs]))
    have g := gap r (by simp)
    have := r.rises
    simp only [mass, h]
    split <;> split <;> split <;> omega

theorem anchor (rows : List Row) (x : Nat)
    (disjoint : ∀ r ∈ rows, r.key ≠ x) :
    mass (fun r => r.raw ≤ x) rows =
      mass (fun r => r.key < x) rows +
      mass (fun r => r.raw ≤ x ∧ x < r.key) rows := by
  induction rows with
  | nil => simp [mass]
  | cons r rs ih =>
    have h := ih (fun s hs => disjoint s (by simp [hs]))
    have g := disjoint r (by simp)
    have := r.rises
    simp only [mass, h]
    split <;> split <;> split <;> omega

-- At the last suffix x below the selected key k, the cut contains the
-- entire tie class, as well as all keys strictly between x and k.
theorem bracket (rows : List Row) (x k : Nat) (lt : x < k)
    (gap : ∀ r ∈ rows, r.raw < k → r.raw ≤ x)
    (disjoint : ∀ r ∈ rows, r.key ≠ x) :
    mass (fun r => r.key ≤ k) rows =
      mass (fun r => r.key < x) rows +
      mass (fun r => r.raw ≤ x ∧ x < r.key ∧ r.key ≤ k) rows := by
  induction rows with
  | nil => simp [mass]
  | cons r rs ih =>
    have h := ih (fun s hs => gap s (by simp [hs])) (fun s hs => disjoint s (by simp [hs]))
    have g := gap r (by simp)
    have ne := disjoint r (by simp)
    have := r.rises
    simp only [mass, h]
    split <;> split <;> split <;> omega

-- Local suffixes may already be full interval suffixes. Equality on both
-- sides of the cut must then be included.
theorem localCut (rows : List (Nat × Nat)) (x : Nat)
    (le : ∀ r ∈ rows, r.1 ≤ r.2) :
    (rows.filter (fun r => decide (r.1 ≤ x))).length =
      (rows.filter (fun r => decide (r.2 < x))).length +
      (rows.filter (fun r => decide (r.1 ≤ x ∧ x ≤ r.2))).length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have h := ih (fun s hs => le s (by simp [hs]))
    have g := le r (by simp)
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

#print axioms localCut
#print axioms correction
#print axioms anchor
#print axioms bracket
end CutIndex
