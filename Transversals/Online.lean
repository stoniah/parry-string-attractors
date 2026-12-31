/- A failed copy of the common left context protects all its positions.
   A candidate has length d+1, the common suffix has length d. -/
namespace Transversals.Online

variable {A : Type} {n d b : Nat} {w t : Nat → A}

def Occ (w t : Nat → A) (n d i : Nat) : Prop :=
  i+d < n ∧ ∀ j, j ≤ d → w (i+j) = t j

def Covered (w t : Nat → A) (n d p : Nat) : Prop :=
  ∃ i, Occ w t n d i ∧ i ≤ p ∧ p ≤ i+d

theorem protectedBlock
    (distinct : ∀ i, i < d → t i ≠ t d)
    (block : ∀ i, i < d → w (b+i) = t (i+1))
    (miss : ¬ ∃ i, Occ w t n d i ∧ i+d+1 = b+d)
    {p : Nat} (lo : b ≤ p) (hi : p < b+d) :
    ¬ Covered w t n d p := by
  rintro ⟨i, occ, le, ge⟩
  rcases Nat.lt_trichotomy (i+d+1) (b+d) with h|h|h
  · have eq := block (i+d-b) (by omega)
    rw [show b+(i+d-b) = i+d by omega, occ.2 d (by omega)] at eq
    exact distinct _ (by omega) eq.symm
  · exact miss ⟨i, occ, h⟩
  · have eq := occ.2 (b+d-1-i) (by omega)
    have last := block (d-1) (by omega)
    rw [show d-1+1 = d by omega] at last
    rw [show i+(b+d-1-i) = b+(d-1) by omega, last] at eq
    exact distinct _ (by omega) eq.symm

theorem uncoveredLetter
    (distinct : ∀ i, i < d → t i ≠ t d)
    (fits : b+d ≤ n)
    (block : ∀ i, i < d → w (b+i) = t (i+1))
    (miss : ¬ ∃ i, Occ w t n d i ∧ i+d+1 = b+d)
    (failed : ∃ p, p < n ∧ w p = t 0 ∧ ¬ Occ w t n d p)
    (z : A) (present : ∃ p, p < n ∧ w p = z) :
    ∃ p, p < n ∧ w p = z ∧ ¬ Covered w t n d p := by
  by_cases inside : ∃ j, j < d ∧ t (j+1) = z
  · obtain ⟨j, hj, hz⟩ := inside
    exact ⟨b+j, by omega, (block _ hj).trans hz,
      protectedBlock distinct block miss (by omega) (by omega)⟩
  have onlyStart : ∀ p, w p = z → Covered w t n d p →
      Occ w t n d p ∧ t 0 = z := by
    rintro p hp ⟨i, occ, le, ge⟩
    by_cases h : i = p
    · subst i
      exact ⟨occ, (occ.2 0 (by omega)).symm.trans hp⟩
    have e := occ.2 (p-i) (by omega)
    rw [show i+(p-i) = p by omega, hp] at e
    exact False.elim (inside ⟨p-i-1, by omega, by
      rw [show p-i-1+1 = p-i by omega]; exact e.symm⟩)
  by_cases h : t 0 = z
  · obtain ⟨p, hp, e, no⟩ := failed
    exact ⟨p, hp, e.trans h, fun c => no (onlyStart _ (e.trans h) c).1⟩
  obtain ⟨p, hp, e⟩ := present
  exact ⟨p, hp, e, fun c => h (onlyStart _ e c).2⟩

#print axioms protectedBlock
#print axioms uncoveredLetter
end Transversals.Online
