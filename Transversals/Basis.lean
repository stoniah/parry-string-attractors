import Std

/-! Local lemmas for minimal missed factors. The word is the first n cells of w.
    The queried suffix Uy is the first d+1 cells of u, where |U| = d. -/
namespace Transversals.Basis
set_option autoImplicit false

variable {A : Type} {w u : Nat → A} {n d b : Nat}

def Copy (w u : Nat → A) (n d j : Nat) : Prop :=
  j+d < n ∧ ∀ i, i ≤ d → w (j+i) = u i

def Hit (w u : Nat → A) (n d p : Nat) : Prop :=
  ∃ j, Copy w u n d j ∧ j ≤ p ∧ p ≤ j+d

-- Immediately after a failed xU, the first z of U is uncovered by Uy.
-- Here b is the position of x.
theorem firstUncovered
    (avoid : ∀ i, i ≤ d → u i ≠ w b)
    (miss : ¬ Copy w u n d (b+1))
    (prefixEq : ∀ i, i < d → w (b+1+i) = u i)
    {i : Nat} (hi : i < d)
    (first : ∀ r, r < i → u r ≠ u i) :
    ¬ Hit w u n d (b+1+i) := by
  rintro ⟨j, copy, lo, hi'⟩
  have eq := copy.2
  by_cases before : j ≤ b
  · have h := eq (b-j) (by omega)
    rw [show j+(b-j) = b by omega] at h
    exact avoid (b-j) (by omega) h.symm
  have ne : j ≠ b+1 := fun e => miss (e ▸ copy)
  have h := eq (b+1+i-j) (by omega)
  rw [show j+(b+1+i-j) = b+1+i by omega, prefixEq i hi] at h
  exact first (b+1+i-j) (by omega) h.symm

-- A whole letter class covered by Uy must be y, which occurs only
-- at the last offset. Every occurrence of y therefore ends a copy.
theorem endpoint
    (avoid : ∀ i, i ≤ d → u i ≠ w b)
    (miss : ¬ Copy w u n d (b+1))
    (fits : b+d < n)
    (prefixEq : ∀ i, i < d → w (b+1+i) = u i)
    (z : A) (present : ∃ p, p < n ∧ w p = z)
    (full : ∀ p, p < n → w p = z → Hit w u n d p) :
    u d = z ∧ (∀ i, i < d → u i ≠ z) ∧
      ∀ p, p < n → w p = z → ∃ j, Copy w u n d j ∧ j+d = p := by
  have interior : ∀ i, i < d → u i ≠ z := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi e
      have first : ∀ r, r < i → u r ≠ u i := by
        intro r hr
        rw [e]
        exact ih r hr (by omega)
      exact firstUncovered avoid miss prefixEq hi first
        (full _ (by omega) ((prefixEq i hi).trans e))
  have ends : ∀ p, p < n → w p = z →
      u d = z ∧ ∃ j, Copy w u n d j ∧ j+d = p := by
    intro p hp ep
    obtain ⟨j, c, lo, hi⟩ := full _ hp ep
    have e := c.2 (p-j) (by omega)
    rw [show j+(p-j) = p by omega, ep] at e
    have last : p-j = d := by
      apply Classical.byContradiction
      intro h
      exact interior (p-j) (by omega) e.symm
    rw [last] at e
    exact ⟨e.symm, j, c, by omega⟩
  obtain ⟨p, hp, ep⟩ := present
  exact ⟨(ends p hp ep).1, interior, fun q hq eq => (ends q hq eq).2⟩

-- A shortest chain has c vertices. A longer one has at least c+1.
-- The rows supply d letters per vertex. At most d symbols occur inside.
theorem chainBudget {c k a : Nat} (small : a ≤ d)
    (budget : (2*c+1)*d + (k-a) ≤ n) :
    2*(c*d+1)+k ≤ n+2 := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at budget
  omega

-- At least 2*r-s letters among the r repeated ones occur exactly twice.
-- The bound on possible endpoint pairs increases with r.
theorem pairMonotone (s : Nat) {r m : Nat} (h : r ≤ m) :
    r*r-(2*r-s) ≤ m*m-(2*m-s) := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.succ_mul m m.succ, Nat.mul_succ m m]
    by_cases h0 : m = 0
    · subst m
      simp only [Nat.zero_mul] at ih
      omega
    · omega

#print axioms firstUncovered
#print axioms endpoint
#print axioms chainBudget
#print axioms pairMonotone
end Transversals.Basis
