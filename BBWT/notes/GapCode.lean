import Std

/-! Local arithmetic of the gap code. The row counts and the identification
    of descents with increases in the inversion sequence are hand proofs. -/
namespace BBWTGapCode

/-- An adjacent difference of inversion digits, reduced modulo i. -/
def residue (i a b : Nat) := if a < b then a + i - b else a - b

theorem digit {i a b : Nat} (ha : a < i) (hb : b ≤ i) :
    residue i a b < i ∧ residue i a b + b = a + (if a < b then i else 0) := by
  unfold residue
  split <;> omega

/-- The gap and the following inversion digit recover both unknowns. -/
theorem recover {i a b gap delta : Nat} (ha : a < i)
    (h : gap + b = i * delta + a) :
    (gap + b) / i = delta ∧ (gap + b) % i = a := by
  rw [h, Nat.add_comm (i * delta), Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  exact ⟨rfl, rfl⟩

theorem normalForm {i a b gap delta : Nat} (ha : a < i) (hb : b ≤ i)
    (h : gap + b = i * delta + a) :
    ∃ x, delta = x + (if a < b then 1 else 0) ∧
         gap = residue i a b + i * x ∧ gap % i = residue i a b := by
  obtain ⟨lt, eq⟩ := digit ha hb
  have pos : a < b → delta ≠ 0 := by
    intro hab hz
    rw [hz, Nat.mul_zero] at h
    omega
  have step : ∃ x, delta = x + (if a < b then 1 else 0) := by
    split
    · exact ⟨delta - 1, by omega⟩
    · exact ⟨delta, rfl⟩
  obtain ⟨x, hx⟩ := step
  rw [hx, Nat.mul_add] at h
  have hg : gap = residue i a b + i * x := by
    split at h <;> simp only [Nat.mul_one, Nat.mul_zero] at h <;> split at eq <;> omega
  refine ⟨x, hx, hg, ?_⟩
  rw [hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

/-- Every gap can be decoded, and a tie in length forbids a descent. -/
theorem unpack {i : Nat} (hi : 0 < i) (gap b : Nat) :
    let a := (gap+b) % i
    let delta := (gap+b) / i
    a < i ∧ gap+b = i * delta + a ∧ (delta = 0 → b ≤ a) := by
  dsimp
  have h := Nat.div_add_mod (gap+b) i
  refine ⟨Nat.mod_lt _ hi, h.symm, ?_⟩
  intro hz
  rw [hz, Nat.mul_zero] at h
  omega

#print axioms recover
#print axioms normalForm
#print axioms unpack
end BBWTGapCode
