import Std

/-! The structural part of the mask reduction in masks.md.
The vectors are represented by membership in coordinate documents. -/
namespace MaskOV
open List
variable {α ι : Type} {a b c : α} {s t x y : List α}

theorem uniqueOverlap (h : s.Nodup) (p : a :: c :: t <:+: s)
    (q : c :: (t ++ [b]) <:+: s) : a :: c :: (t ++ [b]) <:+: s := by
  induction s with
  | nil => simp at p
  | cons d s ih =>
    obtain ⟨hd, hs⟩ := nodup_cons.mp h
    rcases infix_cons_iff.mp p with ⟨r, hr⟩ | ps
    · simp only [cons_append, cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hac : a ≠ c := fun e => hd (by simp [e])
      have hc := (nodup_cons.mp hs).1
      rcases infix_cons_iff.mp q with ⟨w, hw⟩ | qs
      · simp at hw
        exact (hac hw.1.symm).elim
      rcases infix_cons_iff.mp qs with pref | sub
      · obtain ⟨w, hw⟩ := pref
        exact IsPrefix.isInfix ⟨w, by simp only [cons_append, hw]⟩
      · exact (hc (sub.subset (by simp))).elim
    · rcases infix_cons_iff.mp q with ⟨w, hw⟩ | qs
      · simp at hw
        exact (hd (ps.subset (by simp [hw.1]))).elim
      · exact infix_cons (ih hs ps qs)

def pairMAW (s : List α) (a b : α) : Prop :=
  a ∈ s ∧ b ∈ s ∧ ¬ [a,b] <:+: s

def chosen (x y : List α) (col : ι → List α) (a b : α) : Prop :=
  pairMAW (x ++ y) a b ∧ ¬ pairMAW x a b ∧ ¬ pairMAW y a b ∧
  ∀ i, ¬ pairMAW (col i) a b

def orthogonal (col : ι → List α) (a b : α) : Prop :=
  ∀ i, ¬ (a ∈ col i ∧ b ∈ col i)

theorem selection {col : ι → List α}
    (disj : ∀ z, z ∈ x → z ∈ y → False)
    (sep : ∀ i, ¬ [a,b] <:+: col i) :
    chosen x y col a b ↔ ¬ [a,b] <:+: x ++ y ∧
      (a ∈ x ∧ b ∈ y ∨ a ∈ y ∧ b ∈ x) ∧ orthogonal col a b := by
  have hx : x <:+: x ++ y := ⟨[], y, by simp⟩
  have hy : y <:+: x ++ y := ⟨x, [], by simp⟩
  constructor
  · rintro ⟨⟨ha,hb,hn⟩, nx, ny, cols⟩
    refine ⟨hn, ?_, fun i hh => cols i ⟨hh.1, hh.2, sep i⟩⟩
    rcases mem_append.mp ha with ax | ay <;> rcases mem_append.mp hb with bx | by'
    · exact (nx ⟨ax, bx, fun f => hn (f.trans hx)⟩).elim
    · exact Or.inl ⟨ax, by'⟩
    · exact Or.inr ⟨ay, bx⟩
    · exact (ny ⟨ay, by', fun f => hn (f.trans hy)⟩).elim
  · rintro ⟨hn, h, hc⟩
    refine ⟨⟨?_, ?_, hn⟩, ?_, ?_, fun i hh => hc i ⟨hh.1, hh.2.1⟩⟩
    · exact mem_append.mpr (h.elim (fun t => .inl t.1) (fun t => .inr t.1))
    · exact mem_append.mpr (h.elim (fun t => .inr t.2) (fun t => .inl t.2))
    · intro px
      exact h.elim (fun t => disj b px.2.1 t.2) (fun t => disj a px.1 t.1)
    · intro py
      exact h.elim (fun t => disj a t.1 py.1) (fun t => disj b t.2 py.2.1)

theorem backwards (disj : ∀ z, z ∈ x → z ∈ y → False)
    (ax : a ∈ x) (by' : b ∈ y) : ¬ [b,a] <:+: x ++ y := by
  induction x with
  | nil => simp at ax
  | cons c x ih =>
    intro occurs
    rcases infix_cons_iff.mp occurs with ⟨r, hr⟩ | rest
    · simp at hr
      exact disj b (by simp [hr.1]) by'
    rcases mem_cons.mp ax with e | ax'
    · have ha : a ∈ x ++ y := rest.subset (by simp)
      rcases mem_append.mp ha with ax' | ay
      · exact ih (fun z hz => disj z (mem_cons_of_mem _ hz)) ax' rest
      · exact disj a (by simp [e]) ay
    · exact ih (fun z hz => disj z (mem_cons_of_mem _ hz)) ax' rest

theorem nonempty {col : ι → List α} (disj : ∀ z, z ∈ x → z ∈ y → False)
    (sep : ∀ a b, a ∈ x ++ y → b ∈ x ++ y → ∀ i, ¬ [a,b] <:+: col i) :
    (∃ a b, chosen x y col a b) ↔ ∃ a b, a ∈ x ∧ b ∈ y ∧ orthogonal col a b := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨_, ab | ba, no⟩ := (selection disj (sep a b h.1.1 h.1.2.1)).mp h
    · exact ⟨a, b, ab.1, ab.2, no⟩
    · exact ⟨b, a, ba.2, ba.1, fun i h' => no i h'.symm⟩
  · rintro ⟨a, b, ax, by', no⟩
    refine ⟨b, a, (selection disj (sep b a (by simp [by']) (by simp [ax]))).mpr ?_⟩
    exact ⟨backwards disj ax by', .inr ⟨by', ax⟩, fun i h' => no i h'.symm⟩

end MaskOV
