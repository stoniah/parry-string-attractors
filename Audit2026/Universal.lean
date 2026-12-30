import Std

/-! Simultaneous projections, for the type of surviving row identities.
    Short and long are the ranks of D- and U-symbol contexts. -/
namespace Universal

variable {α β : Type}

-- Moving an occurrence left over equal labels preserves the spelling.
theorem slide (label : α → β) (x : α) (a b : List α)
    (same : ∀ y ∈ a, label y = label x) :
    (a ++ x :: b).map label = label x :: (a ++ b).map label := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, List.map_cons]
    rw [ih (fun z hz => same z (by simp [hz])), same y (by simp)]

-- No assumption of a strict total order on row IDs.
theorem spell {r : α → α → Prop} (label : α → β)
    (ties : ∀ x y, r x y → r y x → label x = label y)
    {xs ys : List α} (perm : xs.Perm ys) (l : xs.Pairwise r) (s : ys.Pairwise r) :
    xs.map label = ys.map label := by
  induction xs generalizing ys with
  | nil => rw [← perm.nil_eq]
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (perm.mem_iff.mp (by simp : x ∈ x :: xs))
    have tail := (perm.trans List.perm_middle).cons_inv
    have sub := (List.Sublist.refl a).append ((List.Sublist.refl b).cons x)
    have same : ∀ y ∈ a, label y = label x := by
      intro y hy
      have yy : y ∈ xs := tail.mem_iff.mpr (by simp [hy])
      exact ties y x ((List.pairwise_append.mp s).2.2 y hy x (by simp))
        ((List.pairwise_cons.mp l).1 y yy)
    rw [List.map_cons, slide label x a b same, ih tail (List.pairwise_cons.mp l).2
      (s.sublist sub)]

def InOrder (near : α → Prop) (short long : α → Nat) (i j : α) : Prop :=
  short i ≤ short j ∧ (¬ near i → ¬ near j → long i ≤ long j)

-- The order conditions are automatic for a sorted projection because all
-- surviving rows agree at depth D and all far rows agree at depth U with
-- their fixed reference keys. The hypotheses on labels use only the reference.
theorem simultaneous {γ : Type} (near : α → Prop) (short long : α → Nat)
    (label : α → β)
    (covered : ∀ i j, short i = short j → (near i ∨ near j) → label i = label j)
    (modal : ∀ i j, ¬ near i → ¬ near j → long i = long j → label i = label j)
    (rows : γ → List α) (perm : ∀ u v, (rows u).Perm (rows v))
    (sorted : ∀ u, (rows u).Pairwise (InOrder near short long)) :
    ∀ u v, (rows u).map label = (rows v).map label := by
  intro u v
  refine spell label ?_ (perm u v) (sorted u) (sorted v)
  intro x y xy yx
  by_cases h : near x ∨ near y
  · exact covered x y (Nat.le_antisymm xy.1 yx.1) h
  · have a : ¬ near x := fun t => h (.inl t)
    have b : ¬ near y := fun t => h (.inr t)
    exact modal x y a b (Nat.le_antisymm (xy.2 a b) (yx.2 b a))

#print axioms simultaneous
end Universal
