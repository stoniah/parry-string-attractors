import BBWT.notes.BWDistance

/-! The truncated version of the weighted edge charge in DynamicBWT/batch.md.
    The at-most-one-frequent-extension lemma supplies the small child. -/

namespace CappedMatch

theorem capped (w B M u v : Nat) (hw : 0 < w) (split : u+v ≤ M)
    (small : u ≤ B ∨ v ≤ B) :
    let C := (w+1)*B
    (w+1)*(min u C)^w*min v C ≤ (min M C)^(w+1) := by
  let C := (w+1)*B
  change (w+1)*(min u C)^w*min v C ≤ (min M C)^(w+1)
  by_cases h : M ≤ C
  · rw [Nat.min_eq_left h]
    exact BWDistance.splitCost w _ _ M (by omega)
  rw [Nat.min_eq_right (by omega : C ≤ M), Nat.pow_succ]
  rcases small with hu | hv
  · have one : (w+1)*min u C ≤ C := Nat.mul_le_mul_left _ (by omega)
    have step : (w+1)*(min u C)^w ≤ C^w := by
      obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
      rw [hp, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm ((min u C)^p),
          ← Nat.mul_assoc, Nat.mul_comm (C^p)]
      rw [hp] at one
      exact Nat.mul_le_mul one (Nat.pow_le_pow_left (by omega) _)
    exact Nat.mul_le_mul step (by omega)
  · have one : (w+1)*min v C ≤ C := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm (w+1), Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) one

structure Edge (B : Nat) where
  old : Nat
  near : Nat
  other : Nat
  split : near+other ≤ old
  small : near ≤ B ∨ other ≤ B

def before {B : Nat} (w : Nat) : List (Edge B) → Nat
  | [] => 1
  | h :: t => (min h.old ((w+1)*B))^(w+1) * before w t

def afterStep {B : Nat} (w : Nat) : List (Edge B) → Nat
  | [] => 1
  | h :: t => ((min h.near ((w+1)*B))^w * min h.other ((w+1)*B)) * afterStep w t

theorem charge {B w : Nat} (hw : 0 < w) (edges : List (Edge B)) :
    (w+1)^edges.length * afterStep w edges ≤ before w edges := by
  induction edges with
  | nil => simp [afterStep, before]
  | cons h t ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ (w+1), afterStep, before,
        Nat.mul_mul_mul_comm, ← Nat.mul_assoc (w+1)]
    exact Nat.mul_le_mul (capped w B _ _ _ hw h.split h.small) ih

#print axioms capped
#print axioms charge
end CappedMatch
