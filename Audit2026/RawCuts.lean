import BBWT.notes.Collisions

/-! Injectivity of the two literal left shifts used in collisions.md.
    The input is X p^k. Its first cut is after X p^t. The second cut
    offsets in the note are measured from U, one place after the start
    of the first image. Both coordinates below are taken modulo q+k. -/
namespace BBWTCollision

set_option autoImplicit false

private theorem positiveResidue {n x y : Nat}
    (hx : 0 < x) (bx : x ≤ n) (hy : 0 < y) (by' : y ≤ n)
    (e : x % n = y % n) : x = y := by
  rcases Nat.eq_or_lt_of_le bx with rfl | bx
  · rw [Nat.mod_self] at e
    rcases Nat.eq_or_lt_of_le by' with rfl | by'
    · rfl
    · rw [Nat.mod_eq_of_lt by'] at e
      omega
  · rw [Nat.mod_eq_of_lt bx] at e
    rcases Nat.eq_or_lt_of_le by' with rfl | by'
    · rw [Nat.mod_self] at e
      omega
    · rwa [Nat.mod_eq_of_lt by'] at e

private theorem cancelOne {n x y : Nat} (hn : 0 < n)
    (e : (x + 1) % n = (y + 1) % n) : x % n = y % n := by
  have h := congrArg (fun w => (w + (n-1)) % n) e
  change ((x+1) % n + (n-1)) % n = ((y+1) % n + (n-1)) % n at h
  rwa [Nat.mod_add_mod, Nat.mod_add_mod, show x+1+(n-1) = x+n by omega,
    show y+1+(n-1) = y+n by omega, Nat.add_mod_right, Nat.add_mod_right] at h

def rawCuts (q k : Nat) (a : Bool) (i h g : Nat) : Nat × Nat :=
  let c := if a then codeA q i h g else codeB q i h g
  ((q + c.1) % (q+k), (c.2.1 + 1) % (q+k))

theorem rawCuts_injective {q k i h g j s t : Nat} {a b : Bool} (hq : 3 ≤ q)
    (hi : 0 < i) (hh : 0 < h) (hg : 0 < g) (hu : i+h+g = k)
    (hj : 0 < j) (hs : 0 < s) (ht : 0 < t) (hv : j+s+t = k)
    (e : rawCuts q k a i h g = rawCuts q k b j s t) :
    a = b ∧ i = j ∧ h = s ∧ g = t := by
  simp only [rawCuts, Prod.mk.injEq] at e
  obtain ⟨e₁, e₂⟩ := e
  have e₃ := cancelOne (by omega) e₂
  clear e₂
  cases a <;> cases b <;> simp [codeA, codeB] at e₁ e₃ ⊢ <;>
    have h₁ := positiveResidue (by omega) (by omega) (by omega) (by omega) e₁ <;>
    have h₂ := positiveResidue (by omega) (by omega) (by omega) (by omega) e₃ <;>
    omega

#print axioms rawCuts_injective

end BBWTCollision
