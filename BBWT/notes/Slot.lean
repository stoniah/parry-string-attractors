import BBWT.Inversion

/-! Marked cuts and orientation of the image tests, using the concrete BBWT. -/
namespace LinearBBWT.Slot
set_option autoImplicit false
noncomputable section

def slide : Word → Word
  | [] => []
  | x :: u => u ++ [x]

def back (w : Word) : Word := (slide w.reverse).reverse

theorem undo (w : Word) : back (slide w) = w := by
  cases w <;> simp [slide,back]

theorem redo (w : Word) : slide (back w) = w := by
  have h := congrArg List.reverse (undo w.reverse)
  simpa [back] using h

def produce (p : Nat) (d c : Word) := slide (bbwt (d ++ p :: c))

theorem recover (p : Nat) (w d c : Word) :
    inverse (back w) = d ++ p :: c ↔ w = produce p d c := by
  constructor
  · intro h
    rw [produce, ← h, rightInverse, redo]
  · intro h
    rw [h,produce,undo,leftInverse]

def cut (p : Nat) (z : Word) (j : Nat) := produce p (z.drop j) (z.take j)

theorem cutGraph (p : Nat) (w z : Word) (j : Nat) :
    (∃ d c : Word, inverse (back w) = d ++ p :: c ∧ z = c ++ d ∧ j = c.length) ↔
    j ≤ z.length ∧ w = cut p z j := by
  constructor
  · rintro ⟨d,c,h,rfl,rfl⟩
    simp [cut,(recover p w d c).mp h]
  · rintro ⟨hj,h⟩
    exact ⟨z.drop j,z.take j,(recover _ _ _ _).mpr h,(List.take_append_drop j z).symm,
      by simp [Nat.min_eq_left hj]⟩

def target (p : Nat) (P : Word → Prop) (w : Word) :=
  ∃ d c : Word, P (c ++ d) ∧ w = produce p d c

def reaches (p : Nat) (P : Word → Prop) (w : Word) :=
  ∃ d c : Word, P (c ++ d) ∧ inverse (back w) = d ++ p :: c

theorem exactTarget (p : Nat) (P : Word → Prop) (w : Word) :
    reaches p P w ↔ target p P w := by
  simp only [reaches,target,recover]

theorem inverseSlot (p : Nat) (P : Word → Prop) (w : Word) :
    reaches p P (inverse w) ↔ ∃ v, target p P v ∧ bbwt v = w := by
  rw [exactTarget]
  constructor
  · exact fun h => ⟨inverse w,h,rightInverse w⟩
  · rintro ⟨v,h,rfl⟩
    rwa [leftInverse]

theorem forwardSlot (p : Nat) (P : Word → Prop) (w : Word) :
    reaches p P (bbwt w) ↔ ∃ v, target p P v ∧ inverse v = w := by
  rw [exactTarget]
  constructor
  · exact fun h => ⟨bbwt w,h,leftInverse w⟩
  · rintro ⟨v,h,rfl⟩
    rwa [rightInverse]

#print axioms cutGraph
#print axioms inverseSlot
#print axioms forwardSlot
end
end LinearBBWT.Slot
