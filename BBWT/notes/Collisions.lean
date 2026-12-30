import Std

/-! Arithmetic of the paired paths in collisions.md. Positions are one-based
    within the rows starting with the largest letter. -/
namespace BBWTCollision

/-- Count rows preceding a full run, including the tie in favor of a. -/
def first (i h : Nat) := i + min (i-1) h
def second (i h : Nat) := h + min h i

theorem shift (i h : Nat) (hi : 0 < i) (hh : 0 < h) :
    second (h+1) i = first i h + 1 ∧ first (h+1) i = second i h + 1 := by
  unfold first second
  omega

/-- Use (first cut parameter, second cut offset from the canonical U)
    as the code. The second cut of A starts i letters after U begins
    its following run, whereas B starts past the single b. -/
def codeA (q i h g : Nat) := (i+g+1, q-1+i, h)
def codeB (q i h g : Nat) := (i+1, q+i+h+1, g-1)

theorem injectA (q i h g j s t : Nat) (e : codeA q i h g = codeA q j s t) :
    i = j ∧ h = s ∧ g = t := by
  simp [codeA] at e
  omega

theorem injectB (q i h g j s t : Nat) (hg : 0 < g) (ht : 0 < t)
    (e : codeB q i h g = codeB q j s t) : i = j ∧ h = s ∧ g = t := by
  simp [codeB] at e
  omega

theorem disjoint (q i h g j s t : Nat) (hs : 0 < s) :
    codeA q i h g ≠ codeB q j s t := by
  intro e
  simp [codeA, codeB] at e
  omega

/-- Offsets lie in range. See Audit2026/RawCuts.lean for literal cut injectivity. -/
theorem valid (q i h g : Nat) (hq : 3 ≤ q)
    (hh : 0 < h) (hg : 0 < g) :
    (codeA q i h g).2.1 < q + (i+h+g) ∧ (codeB q i h g).2.1 ≤ q + (i+h+g) ∧
    (codeA q i h g).1 ≤ i+h+g ∧ (codeB q i h g).1 ≤ i+h+g := by
  unfold codeA codeB
  simp only
  omega

/-- The product estimate with k = q^2 + 4 + d. -/
theorem margin (q d : Int) (hq : 3 ≤ q) (hd : 0 ≤ d) :
    let k := q*q+4+d
    (q*q-q+2)*(k+q)+4 ≤ (k-1)*(k-2) := by
  dsimp
  have hd2 := Int.mul_nonneg hd hd
  have hqd := Int.mul_nonneg (show 0 ≤ q by omega) hd
  have hqqd := Int.mul_nonneg (show 0 ≤ q by omega) hqd
  simp only [show (4 : Int) = 2+2 by decide, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *
  omega

#print axioms shift
#print axioms injectA
#print axioms injectB
#print axioms disjoint
#print axioms valid
#print axioms margin
end BBWTCollision
