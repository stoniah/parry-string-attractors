import Std

/-! Equal-level extension events for spread.md. The passage from a binary
    word to the two tested offsets is a manuscript hypothesis. Here the
    helper relation is quantified over digits, not a prescribed score. -/

namespace Spread
open Classical

abbrev Pairs := Bool → Bool → Prop

noncomputable def bit (p : Prop) : Int := if p then 1 else 0

/-- Bilateral order for a nonempty set of binary extension pairs. -/
noncomputable def order (p : Pairs) : Int :=
  bit (p false false) + bit (p false true) + bit (p true false) + bit (p true true)
  - bit (p false false ∨ p false true) - bit (p true false ∨ p true true)
  - bit (p false false ∨ p true false) - bit (p false true ∨ p true true) + 1

/-- A helper with digit x survives both tests u,v precisely on [u,v]. -/
def helper (u v : Nat) : Pairs := fun l r =>
  ∃ x : Nat, u ≤ x ∧ x ≤ v ∧ (l = true ↔ x = u) ∧ (r = true ↔ x = v)

def add (p : Pairs) (l r : Bool) : Pairs := fun i j =>
  p i j ∨ (i = l ∧ j = r)

theorem diagonal (u : Nat) (l r : Bool) :
    order (add (helper u u) l r) - order (helper u u) =
    if l = false ∧ r = false then -1 else 0 := by
  have hh : helper u u = fun i j => i = true ∧ j = true := by
    funext i j
    apply propext
    constructor
    · rintro ⟨x, h, k, a, b⟩
      exact ⟨a.mpr (by omega), b.mpr (by omega)⟩
    · rintro ⟨a,b⟩
      exact ⟨u, by simp [a,b]⟩
  rw [hh]
  cases l <;> cases r <;> simp [order, add, bit]

theorem separated (u v : Nat) (gap : u+1 < v) (l r : Bool) :
    order (add (helper u v) l r) - order (helper u v) =
    if l = true ∧ r = true then 1 else 0 := by
  have hh : helper u v = fun i j => ¬(i = true ∧ j = true) := by
    funext i j
    apply propext
    constructor
    · rintro ⟨x, _, _, a, b⟩ ⟨hi,hj⟩
      have := a.mp hi
      have := b.mp hj
      omega
    · intro h
      cases i <;> cases j
      · exact ⟨u+1, by simp; omega⟩
      · exact ⟨v, by simp; omega⟩
      · exact ⟨u, by simp; omega⟩
      · simp at h
  rw [hh]
  cases l <;> cases r <;> simp [order, add, bit]

/-- At a targeted residue the adjacent case is excluded, even when the
    offsets depend on the previously revealed digits. -/
theorem notAdjacent (h u v a b : Nat) (hv : v < h)
    (target : 6*u + 6*(h-1-v) + 4*a = 6*(h-1) + 4*b) : v ≠ u+1 := by
  omega

#print axioms diagonal
#print axioms separated
#print axioms notAdjacent
end Spread
