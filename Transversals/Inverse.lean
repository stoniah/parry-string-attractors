import Std

/-! The contribution of one positioned occurrence to interval inversion. -/
namespace Transversals.Inverse
set_option autoImplicit false

structure Span where
  left : Nat
  right : Nat

def covers (p j : Span) : Prop := p.left ≤ j.left ∧ j.right ≤ p.right

def meet (a b : Span) : Span := ⟨max a.left b.left, min a.right b.right⟩

theorem shared (a b j : Span) : covers (meet a b) j ↔ covers a j ∧ covers b j := by
  simp only [covers, meet, Nat.max_le, Nat.le_min]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩, fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem consecutive (a b c j : Span) (h : b.left ≤ c.left) (g : a.right ≤ b.right)
    (u : covers a j) (v : covers c j) : covers b j :=
  ⟨Nat.le_trans h v.1, Nat.le_trans u.2 g⟩

-- For maximal intervals in increasing order, every later hit after a hit
-- is immediately preceded by another hit. prev denotes the preceding hit.
def Block : Bool → List Bool → Prop
  | _, [] => True
  | prev, b :: bs => (prev = true → b = false → true ∉ bs) ∧ Block b bs

def adjacent : Bool → List Bool → Nat
  | _, [] => 0
  | prev, b :: bs => (if prev && b then 1 else 0) + adjacent b bs

theorem count (bs : List Bool) (prev : Bool) (h : Block prev bs) :
    bs.count true = adjacent prev bs + (if prev = false ∧ true ∈ bs then 1 else 0) := by
  induction bs generalizing prev with
  | nil => simp [adjacent]
  | cons b bs ih =>
    rw [Block] at h
    rw [List.count_cons, adjacent, ih b h.2]
    cases prev <;> cases b <;> by_cases e : true ∈ bs <;> simp_all <;> omega

theorem once (bs : List Bool) (h : Block false bs) (hit : true ∈ bs) :
    bs.count true = adjacent false bs + 1 := by
  simpa [hit] using count bs false h

-- A cover is a minimal strict superinterval in the given family.
def Cover (E : Span → Prop) (j a : Span) : Prop :=
  E a ∧ covers a j ∧ a ≠ j ∧
    ∀ c, E c → covers a c → covers c j → c = a ∨ c = j

theorem minimalMeet (E : Span → Prop) (j a b : Span)
    (ha : Cover E j a) (hb : Cover E j b) (ne : a ≠ b)
    (cl : E (meet a b)) : meet a b = j := by
  have ab := (shared a b j).mpr ⟨ha.2.1, hb.2.1⟩
  have sub := (shared a b (meet a b)).mp (by simp [covers])
  rcases ha.2.2.2 _ cl sub.1 ab with h | h
  · rcases hb.2.2.2 _ cl sub.2 ab with g | g
    · exact (ne (h.symm.trans g)).elim
    · exact g
  · exact h

#print axioms shared
#print axioms consecutive
#print axioms count
#print axioms once
#print axioms minimalMeet
end Transversals.Inverse
