import Std

/-! Arithmetic part of a three-move separation. A cut can be represented
by its resulting triple, eliminating its offset from each branch. The
translation between words and the seven branches is proved on paper. -/
namespace SparseDiameter
set_option autoImplicit false
set_option maxHeartbeats 0

structure State where
  e : Int
  x : Int
  y : Int
  z : Int

def Legal (k : Int) (s : State) : Prop :=
  0 ≤ s.e ∧ s.e ≤ 1 ∧ 0 ≤ s.x ∧ 0 ≤ s.y ∧ 0 ≤ s.z ∧ s.x + s.y + s.z = k

-- Staying, cutting before a, cutting before U, or cutting before V.
def Move (k : Int) (s t : State) : Prop :=
  Legal k s ∧ Legal k t ∧ (
    (t.e = s.e ∧ t.x = s.x ∧ t.y = s.y ∧ t.z = s.z) ∨
    (t.e = s.e ∧ t.x = s.x - s.y - s.e ∧ t.z ≤ s.z) ∨
    (t.e = 1 - s.e ∧ t.z = s.y + s.e - s.x - 1 ∧ t.y ≤ s.z) ∨
    (t.e = 1 - s.e ∧ t.x = s.z ∧ t.y + s.y + s.e ≤ s.x) ∨
    (t.e = 1 - s.e ∧ t.x = s.z ∧ t.y ≤ s.y + s.e - 1 ∧
      s.y + s.e - 1 ≤ s.x + t.y) ∨
    (t.e = 1 - s.e ∧ t.z = s.z ∧ t.x ≤ s.x - s.e ∧ s.x - s.e ≤ t.x + s.y) ∨
    (t.e = s.e ∧ t.y = s.z ∧ t.z + s.x + 1 - s.e ≤ s.y))

structure Region (k x y z u v w d : Int) : Prop where
  total : x + y + z = k
  dest : u + v + w = k
  diff : y = x + d + 1
  small : 0 ≤ v
  below : v < d
  above : d < u
  cap : u + v ≤ 2*d
  gap : x ≥ 2*d + 2
  high : z ≥ y + d + 1
  balance : x + y ≥ z + 2*d + 2

def Out (x y z d : Int) (s : State) : Prop :=
  (s.e = 0 ∧ s.x = x ∧ s.y = y ∧ s.z = z) ∨
  (s.e = 1 ∧ s.z = d ∧ s.y ≤ z) ∨
  (s.e = 1 ∧ s.x = z ∧ d ≤ s.y ∧ s.y ≤ y-1) ∨
  (s.e = 1 ∧ s.z = z ∧ s.x ≤ x) ∨
  (s.e = 0 ∧ s.y = z ∧ s.z ≤ d)

def Incoming (u v w : Int) (s : State) : Prop :=
  (s.e = 0 ∧ s.z = u ∧ s.y ≤ s.x + v + 1) ∨
  (s.e = 0 ∧ s.y = s.x + w + 1) ∨
  (s.e = 0 ∧ s.z = w ∧ s.x ≥ u) ∨
  (s.e = 1 ∧ s.z = v ∧ 2*s.x ≤ u) ∨
  (s.e = 1 ∧ s.z ≥ w ∧ s.x ≥ u)

variable {k x y z u v w d : Int} {s t : State}

theorem first (h : Region k x y z u v w d) (a : Move k ⟨0,x,y,z⟩ s) :
    Out x y z d s := by
  cases h
  simp only [Move, Legal] at a
  obtain ⟨_,ls,o⟩ := a
  unfold Out
  rcases o with o|o|o|o|o|o|o
  · exact Or.inl o
  · omega
  · right; left; omega
  · omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem last (h : Region k x y z u v w d) (c : Move k t ⟨1,u,v,w⟩) :
    Incoming u v w t := by
  cases h
  simp only [Move, Legal] at c
  obtain ⟨ls,_,o⟩ := c
  unfold Incoming
  rcases o with o|o|o|o|o|o|o
  · right; right; right; right; omega
  · right; right; right; right; omega
  · right; left; omega
  · left; omega
  · left; omega
  · right; right; left; omega
  · right; right; right; left; omega

theorem separated (h : Region k x y z u v w d) (parity : (u-d) % 2 = 0)
    (a : Move k ⟨0,x,y,z⟩ s)
    (b : Move k s t) (c : Move k t ⟨1,u,v,w⟩) : False := by
  have f := first h a
  have r := last h c
  clear a c
  cases h
  obtain ⟨ls,lt,o⟩ := b
  unfold Legal at ls lt
  rcases f with f|f|f|f|f <;> rcases o with o|o|o|o|o|o|o <;>
    rcases r with r|r|r|r|r <;> omega

theorem family {h : Int}
    (lo : k ≤ 4*x) (hi : 3*(x+d+1) ≤ k) (pos : 1 ≤ h) (nv : 0 ≤ v)
    (room : 2*h+v ≤ d) (ys : y = x+d+1) (zs : z = k-x-y)
    (us : u = d+2*h) (ws : w = k-u-v) :
    Legal k ⟨0,x,y,z⟩ ∧ Legal k ⟨1,u,v,w⟩ ∧
    ∀ p q, Move k ⟨0,x,y,z⟩ p → Move k p q → Move k q ⟨1,u,v,w⟩ → False := by
  have r : Region k x y z u v w d := by constructor <;> omega
  exact ⟨by simp only [Legal]; omega, by simp only [Legal]; omega,
    fun _ _ a b c => separated r (by omega) a b c⟩

-- An explicit four-move path. This uses no covering sets.
theorem four (r : Region k x y z u v w d) :
    Move k ⟨0,x,y,z⟩ ⟨0,x+y-1,z,1⟩ ∧
    Move k ⟨0,x+y-1,z,1⟩ ⟨1,1,0,k-1⟩ ∧
    Move k ⟨1,1,0,k-1⟩ ⟨1,0,k-v,v⟩ ∧
    Move k ⟨1,0,k-v,v⟩ ⟨1,u,v,w⟩ := by
  cases r
  simp only [Move, Legal]
  refine ⟨⟨by omega,by omega,?_⟩,⟨by omega,by omega,?_⟩,
    ⟨by omega,by omega,?_⟩,⟨by omega,by omega,?_⟩⟩
  · right; right; right; right; right; right; exact ⟨trivial,trivial,by omega⟩
  · right; right; right; left; exact ⟨by omega,trivial,by omega⟩
  · right; left; exact ⟨trivial,by omega,by omega⟩
  · right; right; right; right; right; right; exact ⟨trivial,trivial,by omega⟩

theorem notTwo (h : Region k x y z u v w d)
    (a : Move k ⟨0,x,y,z⟩ s) (c : Move k s ⟨1,u,v,w⟩) : False := by
  have f := first h a
  have r := last h c
  have l := a.2.1
  clear a c
  cases h
  unfold Legal at l
  rcases f with f|f|f|f|f <;> rcases r with r|r|r|r|r <;> omega

theorem three (r : Region k x y z u v w d) (odd : (u-d) % 2 = 1) :
    ∃ p : Int, Move k ⟨0,x,y,z⟩ ⟨1,p,x+y-p,z⟩ ∧
      Move k ⟨1,p,x+y-p,z⟩ ⟨0,k-u,0,u⟩ ∧
      Move k ⟨0,k-u,0,u⟩ ⟨1,u,v,w⟩ := by
  cases r
  let p := (x+y-u)/2
  have hp : 2*p = x+y-u := by unfold p; omega
  refine ⟨p,?_⟩
  simp only [Move, Legal]
  refine ⟨⟨by omega,by omega,?_⟩,⟨by omega,by omega,?_⟩,⟨by omega,by omega,?_⟩⟩
  · right; right; right; right; right; left; exact ⟨by omega,trivial,by omega,by omega⟩
  · right; right; left; exact ⟨by omega,by omega,by omega⟩
  · right; right; right; left; exact ⟨by omega,trivial,by omega⟩

#print axioms three
#print axioms notTwo

theorem original {m r : Int} (hm : 14 ≤ m) (lo : 0 ≤ r) (hi : r ≤ 2) :
    Region (3*m+r) (m-3) m (m+3+r) 4 0 (3*m+r-4) 2 := by
  constructor <;> omega

#print axioms four
#print axioms original
#print axioms family
#print axioms first
#print axioms last
#print axioms separated
end SparseDiameter
