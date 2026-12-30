import Std

/-! Local arithmetic of the binary construction and the join proof.
The extension-set and periodicity arguments are proved on paper. -/
namespace ProfileCorners

-- Only a thinner positive level can collide with a negative band.
theorem collision (b k l i j : Nat) (target : k+l+1 = b)
    (positive : i+j+2 ≤ b) (band : 3*i+j = 3*k+l) :
    ∃ t : Nat, 1 ≤ t ∧ i = k+t ∧ j+3*t = l ∧ i+j+2*t = k+l := by
  exact ⟨i-k, by omega⟩

-- For a negative level the offset is a mixed-radix encoding.
theorem code (u v x y m : Nat) (hu : u < m) (hx : x < m)
    (same : u+m*v = x+m*y) : u = x ∧ v = y := by
  have monotone : ∀ a b : Nat, a < b → m*a+m ≤ m*b := by
    intro a b h
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left m h
  rcases Nat.lt_trichotomy v y with h | h | h
  · have := monotone v y h
    omega
  · subst y
    omega
  · have := monotone y v h
    omega

-- At most a quarter of the preceding budget survives per collision.
def lowerLevels (size : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => size/4 + lowerLevels (size/4) t

theorem geometric (size t : Nat) : 3 * lowerLevels size t ≤ size := by
  induction t generalizing size with
  | zero => simp [lowerLevels]
  | succ t ih =>
    rw [lowerLevels]
    have := ih (size/4)
    omega

theorem remain (r size t spoiled : Nat) (half : r = 2*size)
    (bound : spoiled ≤ lowerLevels size t) :
    r ≤ 3*(size-spoiled) := by
  have := geometric size t
  omega

-- If the left match is at most A-p and the right match at most B,
-- the preceding self occurrence is good for every point of the rectangle.
theorem selfShift (A B p x y c : Nat) (ha : A ≤ c) (hx : x+p ≤ A) (hy : y ≤ B)
    (hp : 0 < p) :
    c-p < c ∧ x ≤ c-p ∧ c-A ≤ c-p-x ∧ c-p+y ≤ c+B := by
  omega

-- Two nonexceptional clipped widths in the open strip cannot occur
-- at centers one or more periods apart.
theorem strip (A p base u v : Nat) (gap : u+p ≤ v)
    (pos : 0 < u-base) (first : A < u-base+p) (second : v-base < A) :
    False := by omega

-- After saturation the first width A dominates all later ordinary ones.
theorem saturation (A B base stop u v : Nat) (order : u ≤ v)
    (h : base+A ≤ u) :
    min A (v-base) ≤ min A (u-base) ∧ min B (stop-v) ≤ min B (stop-u) := by
  omega

-- Difference of two one-dimensional indicators for a finite strip.
def step (a i : Nat) : Int := if a ≤ i then 1 else 0
def pulse (a i : Nat) : Int := if a = i then 1 else 0

theorem jump (a b i : Nat) :
    (step a (i+1)-step b (i+1)) - (step a i-step b i) =
      pulse a (i+1)-pulse b (i+1) := by
  unfold step pulse
  repeat' first | split
  all_goals omega

#print axioms collision
#print axioms code
#print axioms geometric
#print axioms remain
#print axioms selfShift
#print axioms strip
#print axioms saturation
#print axioms jump
end ProfileCorners
