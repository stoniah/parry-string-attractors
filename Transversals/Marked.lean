import Std

/-! Exact seed and propagation semantics in a binary grammar expansion.
    Tags have width zero and slots have width one. -/
namespace Transversals.Marked
set_option autoImplicit false

inductive Tree where
  | slot : Tree
  | tag : Nat → Tree
  | fork : Tree → Tree → Tree

open Tree

def width : Tree → Nat
  | slot => 1
  | tag _ => 0
  | fork l r => width l + width r

-- p counts the slots strictly before the tag.
def Occurs : Tree → Nat → Nat → Prop
  | slot, _, _ => False
  | tag a, b, p => a = b ∧ p = 0
  | fork l r, b, p =>
    Occurs l b p ∨ ∃ q, Occurs r b q ∧ p = width l + q

def Seed : Tree → Nat → Tree → Nat → Prop
  | slot, _, _, _ => False
  | tag _, _, _, _ => False
  | fork l r, m, u, d =>
    if m < width l then Seed l m u d
    else (u = l ∧ d = m-width l) ∨ Seed r (m-width l) u d

def Spread : Tree → Nat → Nat → Nat → Prop
  | slot, _, _, _ => False
  | tag a, d, b, k => a = b ∧ k = d
  | fork l r, d, b, k =>
    Spread l (d + width r) b k ∨ Spread r d b k

theorem bound {t : Tree} {b p : Nat} (a : Occurs t b p) : p ≤ width t := by
  induction t generalizing p with
  | slot => contradiction
  | tag => simp [Occurs, width] at *; omega
  | fork l r il ir =>
    rw [width]
    rcases a with h | ⟨q,h,hp⟩
    · have := il h
      omega
    · have := ir h
      omega

theorem spread (t : Tree) (d b k : Nat) :
    Spread t d b k ↔ ∃ p, Occurs t b p ∧ p+k = width t+d := by
  induction t generalizing d with
  | slot => simp [Spread, Occurs]
  | tag =>
    simp [Spread, Occurs, width]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨0,⟨a,rfl⟩,by omega⟩
    · rintro ⟨p,⟨a,h⟩,e⟩
      exact ⟨a,by omega⟩
  | fork l r il ir =>
    rw [Spread, il, ir, width]
    constructor
    · rintro (⟨p,h,hp⟩ | ⟨q,h,hq⟩)
      · exact ⟨p, Or.inl h, by omega⟩
      · exact ⟨width l+q, Or.inr ⟨q,h,rfl⟩, by omega⟩
    · rintro ⟨p,h,hp⟩
      rcases h with a | ⟨q,a,hq⟩
      · exact Or.inl ⟨p,a,by omega⟩
      · exact Or.inr ⟨q,a,by omega⟩

def Delivered (t : Tree) (m b k : Nat) : Prop :=
  ∃ u d, Seed t m u d ∧ Spread u d b k

theorem exactDistance (t : Tree) (m b k : Nat) (valid : m < width t) :
    Delivered t m b k ↔ ∃ p, Occurs t b p ∧ p+k = m := by
  induction t generalizing m with
  | slot => simp [Delivered, Seed, Occurs]
  | tag => simp [width] at valid
  | fork l r il ir =>
    rw [width] at valid
    by_cases h : m < width l
    · have eq : Delivered (fork l r) m b k ↔ Delivered l m b k := by
        simp [Delivered, Seed, h]
      rw [eq, il _ h]
      constructor
      · rintro ⟨p,hp,he⟩
        exact ⟨p,Or.inl hp,he⟩
      · rintro ⟨p,hp,he⟩
        rcases hp with a | ⟨q,_,hpos⟩
        · exact ⟨p,a,he⟩
        · omega
    · have eq : Delivered (fork l r) m b k ↔
          Spread l (m-width l) b k ∨ Delivered r (m-width l) b k := by
        constructor
        · rintro ⟨u,d,hs,hh⟩
          rw [Seed, if_neg h] at hs
          rcases hs with ⟨rfl,rfl⟩ | a
          · exact Or.inl hh
          · exact Or.inr ⟨u,d,a,hh⟩
        · rintro (a | ⟨u,d,hs,hh⟩)
          · exact ⟨l,m-width l,by simp [Seed,h],a⟩
          · exact ⟨u,d,by rw [Seed, if_neg h]; exact Or.inr hs,hh⟩
      rw [eq, spread, ir _ (by omega)]
      constructor
      · rintro (⟨p,hp,he⟩ | ⟨q,hq,he⟩)
        · exact ⟨p,Or.inl hp,by omega⟩
        · exact ⟨width l+q,Or.inr ⟨q,hq,rfl⟩,by omega⟩
      · rintro ⟨p,hp,he⟩
        rcases hp with a | ⟨q,a,hq⟩
        · exact Or.inl ⟨p,a,by omega⟩
        · exact Or.inr ⟨q,a,by omega⟩

theorem covered (t : Tree) (m b len : Nat) (valid : m < width t) :
    (∃ k, Delivered t m b k ∧ k < len) ↔
    ∃ p, Occurs t b p ∧ p ≤ m ∧ m < p+len := by
  constructor
  · rintro ⟨k,h,hk⟩
    obtain ⟨p,hp,he⟩ := (exactDistance t m b k valid).mp h
    exact ⟨p,hp,by omega,by omega⟩
  · rintro ⟨p,hp,h,he⟩
    exact ⟨m-p,(exactDistance t m b (m-p) valid).mpr ⟨p,hp,by omega⟩,by omega⟩

#print axioms bound
#print axioms spread
#print axioms exactDistance
#print axioms covered
end Transversals.Marked
