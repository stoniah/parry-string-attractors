import BBWT.Linear
/-! An ordered list of permutation cycles, stored in reverse reading order. -/
namespace LinearBBWT
set_option autoImplicit false
variable {α β : Type} {f : α → α} {lt : α → α → Prop}

def Loop (f : α → α) (m : α) (t : List α) : Prop :=
  (m :: t).map f = t ++ [m]

/-- Every cycle starts at its least element m, travels backwards through t
    and returns to m. Reversing the entire list gives the reading order. -/
inductive Book (f : α → α) (lt : α → α → Prop) : List α → Prop
  | empty : Book f lt []
  | more {m t r} (cycle : Loop f m t)
      (smaller : ∀ i ∈ t ++ r, lt m i)
      (rest : Book f lt r) : Book f lt ((t ++ [m]) ++ r)

theorem Loop.perm {m : α} {t : List α} (e : Loop f m t) :
    ((t ++ [m]).map f).Perm (t ++ [m]) := by
  have p := List.perm_append_comm (l₁ := t) (l₂ := [m])
  exact (p.map f).trans (by rw [show [m] ++ t = m :: t by rfl, e])

theorem Book.perm {s : List α} (h : Book f lt s) : (s.map f).Perm s := by
  induction h with
  | empty => exact .nil
  | more loop _ _ ih => rw [List.map_append]; exact loop.perm.append ih

theorem Book.transfer {s : List α} (h : Book f lt s) {g : β → β}
    {rel : β → β → Prop} (p : α → β)
    (step : ∀ i ∈ s, p (f i) = g (p i))
    (inc : ∀ i ∈ s, ∀ j ∈ s, lt i j → rel (p i) (p j)) :
    Book g rel (s.map p) := by
  induction h with
  | empty => exact .empty
  | @more m t r loop low _ ih =>
    simp only [List.map_append,List.map_singleton]
    apply Book.more
    · have eq := congrArg (List.map p) loop
      have agree : ((m :: t).map f).map p = ((m :: t).map p).map g := by
        rw [List.map_map,List.map_map]
        apply List.map_congr_left
        intro x hx
        apply step
        simp at hx ⊢
        exact hx.elim (fun e => .inr (.inl e)) (fun e => .inl e)
      rw [agree,List.map_append] at eq
      exact eq
    · intro i hi
      rw [← List.map_append] at hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact inc m (by simp) j (by simp at hj ⊢; exact hj.imp_right Or.inr) (low _ hj)
    · apply ih
      · exact fun i hi => step i (List.mem_append_right _ hi)
      · exact fun i hi j hj => inc i (List.mem_append_right _ hi) j (List.mem_append_right _ hj)

private theorem sameEnd {m i : α} {t u : List α}
    (a : (i :: t).map f = t ++ [m]) (b : (i :: u).map f = u ++ [m])
    (nt : m ∉ t) (nu : m ∉ u) : t = u := by
  induction t generalizing i u with
  | nil =>
    cases u with
    | nil => rfl
    | cons j u => simp at a b nu; simp_all
  | cons j t ih =>
    cases u with
    | nil => simp at a b nt; simp_all
    | cons k u =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at a b
      have jk : j = k := a.1.symm.trans b.1
      subst k
      exact congrArg (j :: ·) (ih (i := j) a.2 b.2 (by simp at nt; exact nt.2)
        (by simp at nu; exact nu.2))

theorem Book.unique {g : Nat → Nat} {s u : Word}
    (a : Book g (· < ·) s) (b : Book g (· < ·) u) (p : s.Perm u) : s = u := by
  induction a generalizing u with
  | empty => exact p.nil_eq
  | @more m t r loop low rest ih =>
    cases b with
    | empty => exact p.eq_nil
    | @more k l v cycle small tail =>
      have le : m ≤ k := by
        have h := p.mem_iff.mpr (show k ∈ (l ++ [k]) ++ v by simp)
        by_cases e : k = m
        · omega
        · exact Nat.le_of_lt (low k (by simp [e] at h; simpa using h))
      have ge : k ≤ m := by
        have h := p.mem_iff.mp (show m ∈ (t ++ [m]) ++ r by simp)
        by_cases e : m = k
        · omega
        · exact Nat.le_of_lt (small m (by simp [e] at h; simpa using h))
      have e : k = m := by omega
      subst k
      have tl := sameEnd (f := g) (m := m) (i := m) loop cycle
        (fun h => Nat.lt_irrefl _ (low _ (List.mem_append_left _ h)))
        (fun h => Nat.lt_irrefl _ (small _ (List.mem_append_left _ h)))
      subst l
      rw [ih tail ((List.perm_append_left_iff _).mp p)]

private theorem following {m i j : α} {t : List α}
    (e : (i :: t).map f = t ++ [m]) (hj : j ∈ t) :
    ∃ l r, t ++ [m] = l ++ j :: f j :: r := by
  induction t generalizing i with
  | nil => contradiction
  | cons x t ih =>
    have ee : (x :: t).map f = t ++ [m] := (List.cons.inj e).2
    rcases List.mem_cons.mp hj with h|h
    · subst j
      exact ⟨[],t.map f,by rw [List.cons_append,← ee]; rfl⟩
    · obtain ⟨l,r,he⟩ := ih (i := x) ee h
      exact ⟨x :: l,r,by rw [List.cons_append,he]; rfl⟩

/-- A row that is not minimal in its cycle has its LF predecessor on its
    immediate left in the decoded word. -/
inductive Iter (g : Nat → Nat) : Nat → Nat → Prop
  | refl (i : Nat) : Iter g i i
  | next {i j : Nat} (t : Iter g (g i) j) : Iter g i j

theorem stay {g : Nat → Nat} {s : Word} (perm : (s.map g).Perm s)
    {i j} (h : Iter g i j) (hi : i ∈ s) : j ∈ s := by
  induction h with
  | refl => exact hi
  | next _ ih => exact ih (perm.mem_iff.mp (List.mem_map_of_mem hi))

theorem Book.adj {g : Nat → Nat} {s : Word} (b : Book g (· < ·) s)
    {i j : Nat} (h : Iter g i j) (hi : i ∈ s) (lt : j < i) :
    ∃ l r, s.reverse = l ++ g i :: i :: r := by
  induction b with
  | empty => contradiction
  | @more m t r loop low rest ih =>
    rcases List.mem_append.mp hi with a|a
    · have ht : i ∈ t := by
        rcases List.mem_append.mp a with c|c
        · exact c
        · have e := stay loop.perm h a
          simp at c e
          rcases e with e|e
          · have := low j (List.mem_append_left _ e); omega
          · omega
      obtain ⟨x,y,e⟩ := following (f := g) (i := m) loop ht
      exact ⟨r.reverse ++ y.reverse,x.reverse,by rw [e]; simp⟩
    · obtain ⟨x,y,e⟩ := ih a
      exact ⟨x,y ++ (t ++ [m]).reverse,by rw [List.reverse_append,e]; simp⟩

end LinearBBWT
