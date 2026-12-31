import Std

/-! Reduction of all boundary paddings to three per side in a binary gap word.
Indices of ones are 0,...,m-1. Gap i precedes one i. Gap m is trailing. -/
namespace Parry.PairCells
set_option autoImplicit false

def pad (q a l : Nat) : Nat :=
  max (if q < l then q+1 else 0) (if a < l then a+1 else 0)

def small (q a l : Nat) : Prop := l = 0 ∨ l = q+1 ∨ l = a+1

def fits (g : Nat → Nat) (i j l r : Nat) : Prop :=
  l ≤ g i ∧ r ≤ g (j+1)

def same (g : Nat → Nat) (i j s t : Nat) : Prop :=
  j-i = t-s ∧ ∀ k, k < j-i → g (i+1+k) = g (s+1+k)

-- One mark at one y, one at the z-th zero in a full gap d.
def hit (p d z y i j l r : Nat) : Prop :=
  (i ≤ y ∧ y ≤ j) ∨ (i < d ∧ d ≤ j) ∨
  (d = i ∧ p < z+l) ∨ (d = j+1 ∧ z ≤ r)

theorem reduce (q a l x p : Nat) (bound : l ≤ p) (g : x = p ∨ x = q ∨ x = a) :
    small q a (pad q a l) ∧ pad q a l ≤ l ∧
    (pad q a l ≤ x ↔ l ≤ x) := by
  unfold small pad
  repeat' first | omega | split

def covers (test : Nat → Nat → Prop) (g : Nat → Nat) (m p d z y : Nat) : Prop :=
  ∀ i j l r, i ≤ j → j < m → l ≤ p → r ≤ p → test l r → fits g i j l r →
    ∃ s t, s ≤ t ∧ t < m ∧ same g i j s t ∧ fits g s t l r ∧ hit p d z y s t l r

theorem sufficient (g : Nat → Nat) (m p q a b d z y : Nat)
    (left : ∀ i, i < m → g i = p ∨ g i = q ∨ g i = a)
    (right : ∀ j, j < m → g (j+1) = p ∨ g (j+1) = q ∨ g (j+1) = b) :
    covers (fun _ _ => True) g m p d z y ↔
    covers (fun l r => small q a l ∧ small q b r) g m p d z y := by
  constructor
  · intro h i j l r ij jm lp rp _ f
    exact h i j l r ij jm lp rp trivial f
  intro h i j l r ij jm lp rp _ f
  obtain ⟨hl, ll, il⟩ := reduce q a l _ p lp (left i (by omega))
  obtain ⟨hr, rr, jr⟩ := reduce q b r _ p rp (right j jm)
  obtain ⟨s,t,st,tm,e,ok,u⟩ :=
    h i j (pad q a l) (pad q b r) ij jm (by omega) (by omega)
      ⟨hl,hr⟩ ⟨il.mpr f.1,jr.mpr f.2⟩
  have sl := (reduce q a l _ p lp (left s (by omega))).2.2
  have tr := (reduce q b r _ p rp (right t tm)).2.2
  refine ⟨s,t,st,tm,e,⟨sl.mp ok.1,tr.mp ok.2⟩,?_⟩
  unfold hit at u ⊢
  omega

-- Third-one stopping case. A leading zero alone cannot certify a hit.
theorem third (q p l r : Nat) (hq : 1 ≤ q) (right : r ≤ p) :
    (l ≤ q ∧ r ≤ p) ∨ (0 < l-1 ∧ l-1 < l+1+r) := by omega

#print axioms sufficient
#print axioms third
end Parry.PairCells
