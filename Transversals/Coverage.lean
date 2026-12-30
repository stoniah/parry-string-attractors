import Std

/-! Local lemmas for the all-transversal criterion and the extremal bound.
    A position in a collection of words includes its block identifier. -/
namespace Transversals
set_option autoImplicit false

variable {A P : Type}

def Every (pos : A → List P) (hit : P → Prop) : Prop :=
  ∀ mark : A → P, (∀ a, mark a ∈ pos a) → ∃ a, hit (mark a)

theorem pivot (pos : A → List P) (hit : P → Prop) :
    Every pos hit ↔ ∃ a, ∀ i ∈ pos a, hit i := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro neg
    have choices : ∀ a, ∃ i, i ∈ pos a ∧ ¬ hit i := by
      intro a
      apply Classical.byContradiction
      intro nope
      exact neg ⟨a, fun i hi => Classical.byContradiction (fun hn => nope ⟨i, hi, hn⟩)⟩
    obtain ⟨mark, hm⟩ := Classical.axiomOfChoice choices
    obtain ⟨a, ha⟩ := h mark (fun a => (hm a).1)
    exact (hm a).2 ha
  · rintro ⟨a, ha⟩ mark hm
    exact ⟨a, ha _ (hm a)⟩

private theorem lengthBound {xs ys : List P} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact absent hy
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have h := ih distinct rest
    rw [List.length_erase_of_mem hx] at h
    cases ys with
    | nil => simp at hx
    | cons => simp only [List.length_cons] at *; omega

-- At the first missing extension, each letter of the common prefix
-- occurs in a failed row. Other letters can only be hit in final cells.
theorem missingExtension {m : Nat} (pos : A → List P) (hit : P → Prop)
    (old : A → Prop) (ends : List P)
    (freq : ∀ a, m ≤ (pos a).length) (nd : ∀ a, (pos a).Nodup)
    (short : ends.length < m)
    (failed : ∀ a, old a → ∃ i ∈ pos a, ¬ hit i)
    (fresh : ∀ a, ¬ old a → ∀ i ∈ pos a, hit i → i ∈ ends) :
    ¬ Every pos hit := by
  intro h
  obtain ⟨a, ha⟩ := (pivot pos hit).mp h
  by_cases e : old a
  · obtain ⟨i, hi, no⟩ := failed a e
    exact no (ha i hi)
  · have sub : pos a ⊆ ends := fun ⦃i⦄ hi => fresh a e i hi (ha i hi)
    exact Nat.not_lt_of_le (Nat.le_trans (freq a) (lengthBound (nd a) sub)) short

-- Given a hit at bridge i, include it in a block of h consecutive bridges.
theorem extendBridge {i h n : Nat} (ok : i < n) (size : 0 < h ∧ h ≤ n) :
    ∃ start, start ≤ i ∧ i < start+h ∧ start+h ≤ n := by
  exact ⟨min i (n-h), by omega⟩

-- Counts of xy and xz are a,b. The s remaining x-positions
-- require both neighboring choices and hence at most min a b.
theorem branch (a b s : Nat) :
    2*(2*a*b + s*min a b) ≤ (a+b+s)*(a+b+s) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega
  · rw [Nat.min_eq_right h]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega

theorem runs {x s r : Nat} (few : 2*r ≤ x+s) (hs : s ≤ x) :
    2*((x-s)*r) ≤ x*x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  have B := Nat.mul_le_mul_right d few
  simp only [Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_add, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc] at B ⊢
  omega

#print axioms pivot
#print axioms missingExtension
#print axioms extendBridge
#print axioms branch
#print axioms runs
end Transversals
