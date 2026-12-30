import Std

/-! Local endpoint tests for the Sturmian recurrence. Distances are
    counted from the near side of a long zero run, starting at one.
    This file treats the padding arithmetic, not word recognition. -/
namespace Sturmian
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- q is 1 if deletion is enabled, otherwise 0. z and o are the two
-- permission bits for a neighboring mark on a child zero or one.
structure Side where
  q : Int
  z : Int
  o : Int
  valid : 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ z ∧ z ≤ q ∧ 0 ≤ o ∧ o ≤ q

variable {a d t r l : Int} {s : Side}

-- A code starting at a parent zero excludes the first parent position
-- if the requested padding is no longer available. This includes
-- losing the first child one when a = 0.
def Exclude (a d : Int) (s : Side) (r l : Int) :=
  0 ≤ r ∧ r ≤ s.q ∧ 0 ≤ l ∧ l ≤ d ∧ a-r < l

def active (a d : Int) (s : Side) := a < d ∨ s.q = 1

def zeroNeighbor (a d : Int) (s : Side) := a = d ∧ s.o = 1

def oneNeighbor (a : Int) (s : Side) (t : Int) :=
  t ≤ a + (if s.q = 0 then 1 else s.z)

-- At a later occurrence the preceding parent zero is the preceding
-- child one. A preceding parent one is the marked zero in a long gap.
def reachZero (d r l : Int) (s : Side) := l = d ∧ r = 1 ∧ s.o = 1
def reachOne (r l : Int) (s : Side) (t : Int) :=
  t ≤ l ∨ (r = 1 ∧ s.z = 1 ∧ t = l+1)

theorem weakest (ha : 0 ≤ a ∧ a ≤ d) (on : active a d s) :
    ∃ r l, Exclude a d s r l ∧
      (reachZero d r l s ↔ zeroNeighbor a d s) ∧
      ∀ t, reachOne r l s t ↔ oneNeighbor a s t := by
  have B := s.valid
  refine ⟨s.q, a+1-s.q, ?_, ?_, ?_⟩
  · unfold Exclude
    unfold active at on
    omega
  · unfold reachZero zeroNeighbor
    omega
  · intro t
    unfold reachOne oneNeighbor
    split <;> omega

theorem dominates (ha : 0 ≤ a ∧ a ≤ d) (test : Exclude a d s r l) :
    active a d s ∧ (zeroNeighbor a d s → reachZero d r l s) ∧
      (oneNeighbor a s t → reachOne r l s t) := by
  have B := s.valid
  unfold Exclude at test
  unfold active zeroNeighbor reachZero oneNeighbor reachOne
  split <;> omega

-- When a = d+1, the parent starts at a one. A padding which
-- specifies this long label is necessarily the entire gap.
theorem longEnd (hr : 0 ≤ r ∧ r ≤ s.q) (hl : d < l ∧ l ≤ d+1) :
    (d+1-r < l ↔ r = 1) ∧
    (d+1-r < l → (r = 1 ∧ s.o = 1 ↔ s.o = 1)) := by
  have B := s.valid
  omega

-- If all intervening gaps have the same size, every feasible center
-- belongs to a feasible block of k centers whenever any such block fits.
theorem extendCenter {f g i k : Int} (hi : f ≤ i ∧ i ≤ g)
    (hk : 1 ≤ k ∧ k ≤ g-f+1) :
    ∃ j, f ≤ j ∧ j ≤ i ∧ i ≤ j+k-1 ∧ j+k-1 ≤ g := by
  exact ⟨min i (g-k+1), by omega⟩

#print axioms weakest
#print axioms dominates
#print axioms longEnd
#print axioms extendCenter
end Sturmian
