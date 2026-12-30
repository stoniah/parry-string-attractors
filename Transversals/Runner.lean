import Std
namespace Transversals.Runner
set_option autoImplicit false
set_option maxHeartbeats 1500000
def Covered (n s l p : Int) :=
  s ≤ p ∧ p < s+4*((n-l-s)/4)+l ∧ (p-s)%4 < l

variable {h i j n s l p : Int}

theorem lift (hc : Covered n s l p) (ok : s + l ≤ n) :
    ∃ k : Int, 0 ≤ k ∧ s+4*k+l ≤ n ∧ s+4*k ≤ p ∧ p < s+4*k+l := by
  unfold Covered at hc
  exact ⟨min ((n-l-s)/4) ((p-s)/4), by omega⟩

theorem rowA (hz : 1 ≤ i ∧ i < h) (ho : 0 ≤ j ∧ j < h)
    (hs : 0 ≤ s ∧ s < 4) (hl : 2 ≤ l ∧ s+l ≤ 4*h) :
    Covered (4*h) s l (4*i) ∨ Covered (4*h) s l (4*j+2) := by
  unfold Covered
  omega

theorem rowB (hz : 0 ≤ i ∧ i < h-1) (ho : 0 ≤ j ∧ j < h)
    (hs : 0 ≤ s ∧ s < 4) (hl : 2 ≤ l ∧ s+l ≤ 4*h) :
    Covered (4*h) s l (4*i+3) ∨ Covered (4*h) s l (4*j+1) := by
  unfold Covered
  omega

theorem rowC (hz : 0 ≤ i ∧ i < h) (ho : 0 ≤ j ∧ j < h)
    (good : i < h-1 ∨ j > 0) (hs : 0 ≤ s ∧ s < 4) (hl : 2 ≤ l ∧ s+l ≤ 4*h+2) :
    Covered (4*h+2) s l (4*i+3) ∨ Covered (4*h+2) s l (4*j+1) := by
  unfold Covered
  omega

-- For periods three and four all occurrences in one fixed phase
-- suffice. Positions and starts are zero-based.
def Cover3 (n s l p : Int) :=
  s ≤ p ∧ p < s+3*((n-l-s)/3)+l ∧ (p-s)%3 < l

theorem lift3 (hc : Cover3 n s l p) (ok : s + l ≤ n) :
    ∃ k : Int, 0 ≤ k ∧ s+3*k+l ≤ n ∧ s+3*k ≤ p ∧ p < s+3*k+l := by
  unfold Cover3 at hc
  exact ⟨min ((n-l-s)/3) ((p-s)/3), by omega⟩

-- (001)^h and (001)^h 0. i,j are run indices and b is the zero offset.
theorem rowD {b r : Int} (hr : r = 0 ∨ r = 1) (hb : b = 0 ∨ b = 1)
    (hz : 0 ≤ i ∧ i < h) (ho : 0 ≤ j ∧ j < h)
    (good : j < h-1 ∨ (i > 0 ∧ (r = 1 ∨ b = 0)))
    (hs : 0 ≤ s ∧ s < 3) (hl : 2 ≤ l ∧ s+l ≤ 3*h+r) :
    Cover3 (3*h+r) s l (3*i+b) ∨ Cover3 (3*h+r) s l (3*j+2) := by
  unfold Cover3
  omega

-- 1(001)^h
theorem rowE {b : Int} (hb : b = 0 ∨ b = 1)
    (hz : 0 ≤ i ∧ i < h)
    (good : (0 < j ∧ j < h) ∨ (j = 0 ∧ b = 1 ∧ i < h-1) ∨
            (j = h ∧ b = 0 ∧ i > 0))
    (hs : 0 ≤ s ∧ s < 3) (hl : 2 ≤ l ∧ s+l ≤ 3*h+1) :
    Cover3 (3*h+1) s l (3*i+1+b) ∨ Cover3 (3*h+1) s l (3*j) := by
  unfold Cover3
  omega

-- (001)^h 00. Every pair works.
theorem rowF {b : Int} (hb : b = 0 ∨ b = 1)
    (hz : 0 ≤ i ∧ i ≤ h) (ho : 0 ≤ j ∧ j < h)
    (hs : 0 ≤ s ∧ s < 3) (hl : 2 ≤ l ∧ s+l ≤ 3*h+2) :
    Cover3 (3*h+2) s l (3*i+b) ∨ Cover3 (3*h+2) s l (3*j+2) := by
  unfold Cover3
  omega

#print axioms lift
#print axioms rowA
#print axioms rowB
#print axioms rowC
#print axioms lift3
#print axioms rowD
#print axioms rowE
#print axioms rowF
end Transversals.Runner
