/- The six-phase witnesses in ternary.md. Coordinates start at zero. -/
namespace Transversals.Ternary
set_option maxHeartbeats 1500000

def hit (n s l p : Nat) : Prop :=
  s ≤ p ∧ p < s + 6*((n-l-s)/6) + l ∧ (p-s)%6 < l

theorem lift {n s l p : Nat} (fits : s+l ≤ n) (ok : hit n s l p) :
    ∃ k : Nat, s+6*k+l ≤ n ∧ s+6*k ≤ p ∧ p < s+6*k+l := by
  unfold hit at ok
  exact ⟨min ((n-l-s)/6) ((p-s)/6), by omega⟩

def good (n x y z : Nat) : Prop :=
  ∀ s l : Nat, s < 6 → 2 ≤ l → s+l ≤ n →
    hit n s l x ∨ hit n s l y ∨ hit n s l z

theorem evenA (h i j k : Nat) (a : 1 ≤ i) (b : i < h) (c : j < h) (d : k < h) :
    good (6*h) (6*i) (6*j+2) (6*k+4) := by
  intro s l _ _ _
  unfold hit
  omega

theorem evenB (h i j k : Nat) (a : i < h) (b : j < h) (c : k+1 < h) :
    good (6*h) (6*i+1) (6*j+3) (6*k+5) := by
  intro s l _ _ _
  unfold hit
  omega

theorem oddA (h i j k : Nat) (a : i < h) (b : j ≤ h) (c : k < h)
    (d : ¬ (i+1 = h ∧ (j = 0 ∨ j = h) ∧ k = 0)) :
    good (6*h+3) (6*i+5) (6*j+1) (6*k+3) := by
  intro s l _ _ _
  unfold hit
  omega

theorem oddB (h i j k : Nat) (a : 1 ≤ i) (b : i ≤ h) (c : j < h) (d : k < h)
    (e : ¬ (i = h ∧ k = 0)) :
    good (6*h+3) (6*i) (6*j+4) (6*k+2) := by
  intro s l _ _ _
  unfold hit
  omega

#print axioms lift
#print axioms evenA
#print axioms evenB
#print axioms oddA
#print axioms oddB
end Transversals.Ternary
