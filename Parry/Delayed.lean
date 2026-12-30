import Parry.GapLift

/-! Conditional lifting and length comparisons in delayed.md.
    The input for the lift is a translated parent occurrence with a
    right-neighbor certificate. Coordinates are those of GapLift.
-/
namespace Parry.Delayed
open Parry.GapLift
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Int → Int} {m p q b g y i j l r d : Int}

-- If a long final label uses the extra neighbor, a full right run can
-- need that neighbor only after the actual last zero has been removed.
theorem longEnd (pos : 1 ≤ q) (unit : p = q+1)
    (edge : Edge p q b (m+1-g) y (s g))
    (removed : m-cut q (m+1-g) y p < last m q b)
    (final : s (last m q b) = p) : b = p ∧ g = m ∧ y = p-1 := by
  by_cases hb : q < b
  · unfold cut last first bit at removed
    unfold Edge at edge
    repeat' first | omega | split at removed
  have E : last m q b = m-1 := by simp [last, first, bit, hb]
  rw [E] at final removed
  unfold Edge at edge
  have aux : m+1-g = 2 → s g = p := by
    intro h
    rw [show g = m-1 by omega, final]
  unfold cut bit at removed
  repeat' first | omega | split at removed

-- Dually, with no trailing zeros, the final one must have been deleted.
theorem shortEnd (pos : 1 ≤ q) (unit : p = q+1)
    (edge : Edge p q b (m+1-g) y (s g))
    (removed : m-cut q (m+1-g) y 0 < last m q b)
    (final : s (last m q b) = q) : b = 0 ∧ g = m-1 := by
  by_cases hb : q < b
  · have E : last m q b = m := by simp [last, first, bit, hb]
    have eq : g = m := by unfold Edge at edge; omega
    rw [E, ← eq] at final
    unfold Edge at edge
    omega
  rw [show last m q b = m-1 by simp [last, first, bit, hb]] at removed
  unfold Edge at edge
  unfold cut bit at removed
  repeat' first | omega | split at removed

-- A parent hit at d in [i-delta,j-1+eta], or just after it when
-- its last symbol equals the final parent symbol and the next differs.
def Certified (s : Int → Int) (m q b g y i j l r d : Int) : Prop :=
  let e := j-1+bit q r
  i-bit q l ≤ d ∧
  (d ≤ e ∨ (d = e+1 ∧ m-cut q (m+1-g) y r < last m q b ∧
    s e = s (last m q b) ∧ s d ≠ s e))

-- Translate a long label to the first zero and a short label to the
-- preceding one. The final two disjuncts spend the extra neighbor.
def Spans (s : Int → Int) (m p q b g y i j l r d : Int) : Prop :=
  (d = i-1 ∧ s d = p ∧ l = p) ∨
  (i ≤ d ∧ d < j) ∨
  (d = j ∧ (s d = q ∨ (s d = p ∧ 1 ≤ r))) ∨
  (d = j ∧ s d = p ∧ r = 0 ∧ b = 0 ∧ g = m-1) ∨
  (d = j+1 ∧ s d = q ∧ r = p ∧ b = p ∧ g = m ∧ y = p-1)

theorem liftHit (pos : 1 ≤ q) (unit : p = q+1)
    (edge : Edge p q b (m+1-g) y (s g))
    (hl : 0 ≤ l ∧ l ≤ p) (hr : 0 ≤ r ∧ r ≤ p)
    (left : q < l → s (i-1) = p) (right : q < r → s j = p)
    (endLabel : s (last m q b) = p ∨ s (last m q b) = q)
    (labels : s d = p ∨ s d = q) (hit : Certified s m q b g y i j l r d) :
    Spans s m p q b g y i j l r d := by
  unfold Certified at hit
  dsimp only at hit
  obtain ⟨lo, alt⟩ := hit
  unfold Spans
  by_cases le : d < i
  · unfold bit at lo
    have eq : d = i-1 := by split at lo <;> omega
    exact .inl ⟨eq, by rw [eq]; exact left (by split at lo <;> omega),
      by split at lo <;> omega⟩
  refine Or.inr ?_
  by_cases mid : d < j
  · exact .inl ⟨by omega, mid⟩
  refine Or.inr ?_
  rcases alt with inside | ⟨eq, trim, same, diff⟩
  · unfold bit at inside
    split at inside <;> omega
  by_cases big : q < r
  · have br : bit q r = 1 := by simp [bit, big]
    rw [br, show j-1+1 = j by omega] at same diff eq
    have ep := right big
    have endp := same.symm.trans ep
    rw [show r = p by omega] at trim
    have need := longEnd pos unit edge trim endp
    omega
  rw [show bit q r = 0 by simp [bit, big]] at eq same diff
  by_cases ordinary : 0 < r ∨ s d = q
  · omega
  have endq : s (last m q b) = q := by omega
  rw [show r = 0 by omega] at trim
  have need := shortEnd pos unit edge trim endq
  omega


-- A and B are the lengths of the two outer letter images.
def cost (A B n z e : Int) := A*n - (A-B)*(z+1-e)

-- Here n counts all letters, z counts ones and e counts endpoint ones.
-- One tight expansion gives u*n-z zeros and n-1+e ones.
theorem compose (A B u n z e : Int) :
    cost A B (u*n-z+(n-1+e)) (n-1+e) e =
    cost (u*A+B) ((u-1)*A+B) n z e := by
  unfold cost
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem separation {A B u : Int} (a : 0 < A) (b : 0 < B) (h : 2 ≤ u) :
    0 < u*A+B-((u-1)*A+B) ∧
    2*(u*A+B-((u-1)*A+B)) < u*A+B := by
  have step := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ A)
  rw [Int.sub_mul, Int.one_mul]
  omega

-- One extra letter outweighs two extra interior ones. This includes
-- lengthening a candidate at either end.
theorem dominates {A B n n' z z' e e' : Int}
    (scale : 0 ≤ A-B) (sep : 2*(A-B) < A)
    (len : n < n') (ones : z'-e' ≤ z-e + 2*(n'-n)) :
    cost A B n z e < cost A B n' z' e' := by
  have x := Int.mul_le_mul_of_nonneg_left ones scale
  have y := Int.mul_lt_mul_of_pos_right sep (by omega : 0 < n'-n)
  unfold cost
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm] at x y ⊢
  omega

#print axioms liftHit
#print axioms compose
#print axioms separation
#print axioms dominates
end Parry.Delayed
