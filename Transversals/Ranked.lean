import Std

/-! Reconstruction of an unfolded ranked grammar, with letter identity
    retained. The exponent in node is one less than the separator count. -/
namespace Transversals.Ranked
set_option autoImplicit false

inductive Tree where
  | empty
  | node (x : Nat) (left right : Tree) (extra : Nat)

def tail (x : Nat) (gap : List Nat) : Nat → List Nat
  | 0 => gap
  | j+1 => gap ++ x :: tail x gap j

def word : Tree → List Nat
  | .empty => []
  | .node x l r j => word l ++ x :: tail x (word r) j

def Above (rank : Nat → Nat) (x : Nat) (s : List Nat) : Prop :=
  ∀ y ∈ s, rank x < rank y

def Ranked (rank : Nat → Nat) : Tree → Prop
  | .empty => True
  | .node x l r _ =>
    Above rank x (word l) ∧ Above rank x (word r) ∧ Ranked rank l ∧ Ranked rank r

theorem split {x : Nat} {l r a b : List Nat}
    (hl : x ∉ l) (hr : x ∉ r)
    (e : l ++ x :: a = r ++ x :: b) : l = r ∧ a = b := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact ⟨rfl, (List.cons.inj e).2⟩
    | cons y ys =>
      exact False.elim (hr (List.mem_cons.mpr (.inl (List.cons.inj e).1)))
  | cons y ys ih =>
    cases r with
    | nil =>
      exact False.elim (hl (List.mem_cons.mpr (.inl (List.cons.inj e).1.symm)))
    | cons z zs =>
      obtain ⟨head, rest⟩ := List.cons.inj e
      obtain ⟨s, t⟩ := ih (fun h => hl (List.mem_cons.mpr (.inr h)))
        (fun h => hr (List.mem_cons.mpr (.inr h))) rest
      exact ⟨by rw [head, s], t⟩

theorem tail_inj {x i j : Nat} {a b : List Nat}
    (ha : x ∉ a) (hb : x ∉ b) (e : tail x a i = tail x b j) :
    a = b ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨e, rfl⟩
    | succ j => simp [tail] at e; exact False.elim (ha (by simp [e]))
  | succ i ih =>
    cases j with
    | zero => simp [tail] at e; exact False.elim (hb (by simp [← e]))
    | succ j =>
      obtain ⟨h, r⟩ := split ha hb e
      exact ⟨h, congrArg Nat.succ (ih r).2⟩

theorem root_min {x y j : Nat} {a b : List Nat} {rank : Nat → Nat}
    (ha : Above rank x a) (hb : Above rank x b)
    (h : y ∈ a ++ x :: tail x b j) : y = x ∨ rank x < rank y := by
  induction j with
  | zero =>
    simp only [tail, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inr (ha y h)
    · exact .inl h
    · exact .inr (hb y h)
  | succ j ih =>
    simp only [tail, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h | h
    · exact .inr (ha y h)
    · exact .inl h
    · exact .inr (hb y h)
    · exact ih (List.mem_append.mpr (.inr (List.mem_cons.mpr h)))

theorem absent {rank : Nat → Nat} {x : Nat} {l : List Nat} (h : Above rank x l) :
    x ∉ l := fun e => Nat.lt_irrefl _ (h x e)

theorem unique {rank : Nat → Nat} {s t : Tree} (hs : Ranked rank s)
    (ht : Ranked rank t) (e : word s = word t) : s = t := by
  induction s generalizing t with
  | empty =>
    cases t with
    | empty => rfl
    | node => simp [word] at e
  | node x l r i il ir =>
    cases t with
    | empty => simp [word] at e
    | node y u v j =>
      obtain ⟨a,b,c,d⟩ := hs
      obtain ⟨f,g,h,k⟩ := ht
      simp only [word] at e
      have xy : x = y := by
        have u1 := root_min (j := i) (y := y) a b (by rw [e]; simp)
        have u2 := root_min (j := j) (y := x) f g (by rw [← e]; simp)
        omega
      subst y
      obtain ⟨le, te⟩ := split (absent a) (absent f) e
      obtain ⟨re, ij⟩ := tail_inj (absent b) (absent g) te
      rw [il c h le, ir d k re, ij]

#print axioms unique
end Transversals.Ranked
