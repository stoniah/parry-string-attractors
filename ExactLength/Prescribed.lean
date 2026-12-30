import Std

/-! Local lemmas for the prescribed-vector construction and the EBF lower bound. -/
namespace Prescribed
open List
variable {α ι : Type} {s x y t u v w : List α}

/-- Fill gaps on a path between two surviving endpoints. -/
def covers (t v x : List α) : Prop := t <+: x ∧ x <+: v

/-- Two filled paths can meet only if one covers the other's original top. -/
theorem crossing (a : covers t v x) (b : covers u w x) :
    covers t v u ∨ covers u w t := by
  rcases prefix_or_prefix_of_prefix a.1 b.1 with h | h
  · exact .inl ⟨h, b.1.trans a.2⟩
  · exact .inr ⟨h, a.1.trans b.2⟩

theorem noCollision (keep : List α → Prop) (ht : keep t) (hu : keep u)
    (disj : ∀ z, keep z → covers t v z → covers u w z → False)
    (a : covers t v x) : ¬ covers u w x := by
  intro b
  rcases crossing a b with h | h
  · exact disj u hu h ⟨⟨[], by simp⟩, b.1.trans b.2⟩
  · exact disj t ht ⟨⟨[], by simp⟩, a.1.trans a.2⟩ h

/-- Eligibility or an opposite column removes the extra bits in gaps. -/
theorem holes (pass live test : ι → Prop) (valid : ∀ i, test i → live i) :
    (∀ i, ¬ (pass i ∧ test i)) ↔ (∀ i, ¬ ((pass i ∧ live i) ∧ test i)) :=
  ⟨fun h i p => h i ⟨p.1.1,p.2⟩, fun h i p => h i ⟨⟨p.1,valid i p.2⟩,p.2⟩⟩

/-- End contexts in one finite word, including its boundary symbols. -/
def follows (s x v : List α) : Prop := ∃ p, p ++ x ++ v = s

theorem chain (a : follows s x v) (b : follows s y v) :
    x <:+ y ∨ y <:+ x := by
  obtain ⟨p, hp⟩ := a
  obtain ⟨q, hq⟩ := b
  have he : q ++ y = p ++ x := append_cancel_right (hq.trans hp.symm)
  exact suffix_or_suffix_of_suffix (l₃ := p ++ x) ⟨p, rfl⟩ ⟨q, he⟩

theorem mono (h : x <:+ y) (a : follows s y v) : follows s x v := by
  obtain ⟨q, rfl⟩ := h
  obtain ⟨p, h⟩ := a
  exact ⟨p ++ q, by simpa [append_assoc] using h⟩

theorem subfilter {β : Type} (p q : β → Bool) (h : ∀ a, p a → q a) (l : List β) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    by_cases t : p a
    · simp [t, h a t]
      exact ih
    · by_cases u : q a
      · simpa [t, u] using ih.cons a
      · simpa [t, u] using ih

open Classical in
noncomputable def tails (s x : List α) (all : List (List α)) :=
  all.filter fun v => decide (follows s x v)

open Classical in
theorem nested (all : List (List α)) (h : x <:+ y) :
    (tails s y all).Sublist (tails s x all) := by
  apply subfilter
  intro a ha
  exact decide_eq_true (mono h (of_decide_eq_true ha))

/-- Equal shortest remaining length and equal cardinality suffice for
    minimization. Use a uniform enumeration of all tails of the word. -/
theorem merge (all : List (List α)) (a : follows s x v) (b : follows s y w)
    (len : v.length = w.length) (num : (tails s x all).length = (tails s y all).length) :
    tails s x all = tails s y all := by
  have hv : v <:+ s := by obtain ⟨p, hp⟩ := a; exact ⟨_, hp⟩
  have hw : w <:+ s := by obtain ⟨p, hp⟩ := b; exact ⟨_, hp⟩
  have eq : v = w := by
    rcases suffix_or_suffix_of_suffix hv hw with h | h
    · exact h.eq_of_length_le (by omega)
    · exact (h.eq_of_length_le (by omega)).symm
  subst w
  rcases chain a b with h | h
  · exact ((nested all h).eq_of_length num.symm).symm
  · exact (nested all h).eq_of_length num

def ebf (s : List α) (a : α) (x : List α) (b : α) : Prop :=
  a :: (x ++ [b]) <:+: s ∧
  (∃ z, z ≠ a ∧ z :: x <:+: s) ∧
  ∃ c, c ≠ b ∧ x ++ [c] <:+: s

/-- Logical core of the coordinate construction, given its three
    occurrence properties and the two guard tests for the candidate. -/
theorem coordinate (a b : α) (pos front back : List α) (docs : ι → List α)
    (A B : ι → Prop) (hp : ebf pos a x b)
    (hf : ¬ ebf front a x b) (hb : ¬ ebf back a x b)
    (row : ∀ i, a :: (x ++ [b]) <:+: docs i ↔ A i)
    (alternate : ∀ i, ∃ z, z ≠ a ∧ z :: x <:+: docs i)
    (split : ∀ i, (∃ c, c ≠ b ∧ x ++ [c] <:+: docs i) ↔ B i) :
    (ebf pos a x b ∧ ¬ ebf front a x b ∧ ¬ ebf back a x b ∧
       ∀ i, ¬ ebf (docs i) a x b) ↔ (∀ i, ¬ (A i ∧ B i)) := by
  constructor
  · rintro ⟨_, _, _, h⟩ i ⟨l,r⟩
    exact h i ⟨(row i).mpr l, alternate i, (split i).mpr r⟩
  · intro h
    refine ⟨hp, hf, hb, ?_⟩
    rintro i ⟨l, _, r⟩
    exact h i ⟨(row i).mp l, (split i).mp r⟩

#print axioms noCollision
#print axioms holes
#print axioms merge
#print axioms coordinate
end Prescribed
