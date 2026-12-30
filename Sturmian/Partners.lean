import Std

/-! Local arithmetic for an alternating word. Indices start at zero.
    The parity p is that of an occurrence start, irrespective of the
    first letter of the word. u and v are the effective neighbor bits. -/
namespace Sturmian.Partners
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Trim where
  a : Int
  b : Int
  u : Int
  v : Int
  valid : 0 ≤ u ∧ u ≤ a ∧ a ≤ 1 ∧ 0 ≤ v ∧ v ≤ b ∧ b ≤ 1

variable {s : Trim} {n m i j k p h : Int}

def Hit (s : Trim) (n i h p : Int) :=
  ∃ x : Int, s.a ≤ x ∧ x+h ≤ n-s.b ∧ x%2 = p ∧ x-s.u ≤ i ∧ i < x+h+s.v

-- A hit on a shorter pattern extends if a longer pattern of the same
-- start parity and length parity occurs. Neighbor hits are retained.
theorem extend (short : Hit s n i h p) (hk : k ≥ 0)
    (existsLong : ∃ y : Int, s.a ≤ y ∧ y+(h+2*k) ≤ n-s.b ∧ y%2 = p) :
    Hit s n i (h+2*k) p := by
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := short
  obtain ⟨y, a, b, c⟩ := existsLong
  by_cases z : x ≤ y
  · exact ⟨x, by omega⟩
  by_cases w : y ≤ x-2*k
  · exact ⟨x-2*k, by omega⟩
  exact ⟨y, by omega⟩

-- Away from the two ends, singleton tests use either the position
-- itself or a permitted neighbor. Both two-letter tests always fit.
theorem middle (lo : 2 ≤ i) (hi : i ≤ n-3)
    (hh : h = 1 ∨ h = 2) (hp : p = 0 ∨ p = 1) :
    Hit s n i h p ↔ h = 2 ∨ i%2 = p ∨ s.u = 1 ∨ s.v = 1 := by
  have B := s.valid
  constructor
  · rintro ⟨x, hx⟩
    omega
  · intro test
    by_cases q : i%2 = p
    · exact ⟨i, by omega⟩
    by_cases r : h = 2 ∨ s.v = 1
    · exact ⟨i-1, by omega⟩
    exact ⟨i+1, by omega⟩

theorem nearLeft (hn : n ≥ 6) (hm : m ≥ 6) (hi : i ≤ 1)
    (hh : 1 ≤ h ∧ h ≤ 2) :
    Hit s n i h p ↔ Hit s m i h p := by
  have B := s.valid
  constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, by omega⟩

theorem nearRight (hn : n ≥ 6) (hm : m ≥ 6) (he : n%2 = m%2)
    (hi : i ≥ n-2) (hh : 1 ≤ h ∧ h ≤ 2) :
    Hit s n i h p ↔ Hit s m (i+m-n) h p := by
  have B := s.valid
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x+m-n, by omega⟩
  · rintro ⟨x, hx⟩
    exact ⟨x+n-m, by omega⟩

#print axioms extend
#print axioms middle
#print axioms nearLeft
#print axioms nearRight
end Sturmian.Partners
