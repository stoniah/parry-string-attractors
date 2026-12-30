import Std

/-! Arithmetic of the weighted endpoint argument in bw-distance.md.
The string decomposition and the asymptotic bounds are hand proofs. -/
namespace BWDistance

theorem twoTerms (a u v : Nat) :
    u^(a+1) + (a+1) * u^a * v ≤ (u+v)^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hv := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (Nat.le_add_right u v) (a+1))
    have h := Nat.add_le_add (Nat.mul_le_mul_right u ih) hv
    rw [Nat.add_mul, ← Nat.mul_add] at h
    rw [Nat.pow_succ (u+v) (a+1), Nat.pow_succ u (a+1), Nat.add_mul (a+1) 1,
        Nat.one_mul, Nat.add_mul, Nat.pow_succ u a]
    simp only [Nat.pow_succ u a] at h
    rw [← Nat.add_assoc]
    rw [← Nat.mul_assoc (a+1), Nat.mul_right_comm _ u v]
    exact h

theorem splitCost (a u v M : Nat) (disjoint : u+v ≤ M) :
    (a+1) * u^a * v ≤ M^(a+1) :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (twoTerms a u v)
    (Nat.pow_le_pow_left disjoint (a+1)))

structure Edge where
  old : Nat
  nearMass : Nat
  otherMass : Nat
  disjoint : nearMass + otherMass ≤ old

def before (a : Nat) : List Edge → Nat
  | [] => 1
  | h :: t => h.old^(a+1) * before a t

def afterStep (a : Nat) : List Edge → Nat
  | [] => 1
  | h :: t => (h.nearMass^a * h.otherMass) * afterStep a t

theorem charge (a : Nat) (edges : List Edge) :
    (a+1)^edges.length * afterStep a edges ≤ before a edges := by
  induction edges with
  | nil => simp [afterStep, before]
  | cons h t ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ (a+1), afterStep, before,
        Nat.mul_mul_mul_comm, ← Nat.mul_assoc (a+1)]
    exact Nat.mul_le_mul (splitCost a _ _ _ h.disjoint) ih

theorem depthStep (a : Nat) (edges : List Edge) {unusedBefore unusedAfter : Nat}
    (shrink : unusedAfter ≤ unusedBefore) :
    (a+1)^edges.length * (afterStep a edges * unusedAfter) ≤
    before a edges * unusedBefore := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (charge a edges) shrink

-- P t is the product of masses, with a additional copies for the near pool.
theorem telescoping (P : Nat → Nat) (c D : Nat)
    (step : ∀ t, t < D → c * P (t+1) ≤ P t) :
    c^D * P D ≤ P 0 := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (step d (by omega)))
      (ih (fun t ht => step t (by omega)))

theorem budget (P : Nat → Nat) (a m D n pool : Nat)
    (start : P 0 ≤ n^(n+a*pool)) (pos : 1 ≤ P D)
    (step : ∀ t, t < D → (a+1)^m * P (t+1) ≤ P t) :
    (a+1)^(m*D) ≤ n^(n+a*pool) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
    (Nat.le_trans (telescoping P _ D step) start)

#print axioms depthStep
#print axioms budget
end BWDistance
