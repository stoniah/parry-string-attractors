import ExactLength.Prescribed

/-! A right fork in a tagged prefix expansion, on actual lists.
Each piece is its payload followed by one marker. Empty payloads
represent additional separators. -/
namespace Tagged
open List
set_option autoImplicit false
variable {α : Type} {a b c d : α} {x u s : List α}

def spell (pieces : List (List α × α)) : List α :=
  pieces.flatMap fun p => p.1 ++ [p.2]

theorem skip (ha : a ∉ u) :
    (a :: x <:+: u ++ s) ↔ a :: x <:+: s := by
  induction u with
  | nil => simp
  | cons z zs ih =>
    simp only [mem_cons, not_or] at ha
    rw [cons_append, infix_cons_iff, cons_prefix_cons, ih ha.2]
    simp [ha.1]

theorem before (hc : c ∉ x) (h : x <+: u ++ c :: s) : x <+: u := by
  induction u generalizing x with
  | nil =>
    cases x with
    | nil => exact prefix_rfl
    | cons z zs =>
      have hz := (cons_prefix_cons.mp h).1
      exact False.elim (hc (by simp [hz]))
  | cons z zs ih =>
    cases x with
    | nil => simp
    | cons w ws =>
      rw [cons_append, cons_prefix_cons] at h
      exact cons_prefix_cons.mpr ⟨h.1, ih (fun e => hc (mem_cons_of_mem _ e)) h.2⟩

theorem atStart (hc : c ∉ x) (hd : d ≠ b)
    (ht : x <+: u → x = u ∨ x ++ [b] <+: u)
    (h : x ++ [d] <+: u ++ c :: s) : x = u := by
  have hx := before hc ((prefix_append x [d]).trans h)
  rcases ht hx with eq | he
  · exact eq
  have h' := he.trans (prefix_append u (c :: s))
  have eq : x ++ [d] = x ++ [b] := by
    rcases prefix_or_prefix_of_prefix h h' with p | p
    · exact p.eq_of_length_le (by simp)
    · exact (p.eq_of_length_le (by simp)).symm
  exact False.elim (hd (by simpa using eq))

/-- A lead letter occurs only at the start of a payload. Markers do
not occur in the query. A longer matching payload continues with b. -/
def valid (a : α) (x : List α) (b : α) (p : List α × α) : Prop :=
  a ∉ p.1.tail ∧ p.2 ∉ a :: x ∧ p.2 ≠ b ∧
  (a :: x <+: p.1 → a :: x = p.1 ∨ (a :: x) ++ [b] <+: p.1)

theorem fork (ps : List (List α × α))
    (ok : ∀ p ∈ ps, valid a x b p) :
    (∃ d, d ≠ b ∧ (a :: x) ++ [d] <:+: spell ps) ↔
      ∃ c, (a :: x, c) ∈ ps := by
  induction ps with
  | nil =>
    simp [spell]
  | cons p ps ih =>
    obtain ⟨u, c⟩ := p
    have vp := ok (u,c) (by simp)
    obtain ⟨clear, outside, diff, longer⟩ := vp
    change a ∉ u.tail at clear
    change c ∉ a :: x at outside
    have ac : a ≠ c := fun e => outside (by simp [e])
    have rest := ih (fun p h => ok p (mem_cons_of_mem _ h))
    have step : spell ((u,c)::ps) = u ++ c :: spell ps := by
      simp [spell]
    rw [step]
    constructor
    · rintro ⟨d, hd, h⟩
      have split : (a :: x) ++ [d] <+: u ++ c :: spell ps ∨
          (a :: x) ++ [d] <:+: spell ps := by
        cases u with
        | nil =>
          rw [nil_append, infix_cons_iff] at h
          exact h
        | cons z zs =>
          rw [cons_append (a := z), infix_cons_iff] at h
          rcases h with pref | tail
          · exact Or.inl pref
          · right
            change a ∉ zs at clear
            rw [cons_append, skip clear, infix_cons_iff, cons_prefix_cons] at tail
            exact tail.resolve_left (fun h => ac h.1)
      rcases split with h | h
      · exact ⟨c, by simp [atStart outside hd longer h]⟩
      · obtain ⟨e, he⟩ := rest.mp ⟨d,hd,h⟩
        exact ⟨e, mem_cons_of_mem _ he⟩
    · rintro ⟨e, he⟩
      rcases mem_cons.mp he with eq | tail
      · cases eq
        exact ⟨c, diff, (show (a :: x) ++ [c] <+: (a :: x) ++ c :: spell ps
          from ⟨spell ps, by simp⟩).isInfix⟩
      · obtain ⟨d, hd, h⟩ := rest.mpr ⟨e,tail⟩
        exact ⟨d,hd,h.trans ⟨u ++ [c], [], by simp⟩⟩

#print axioms fork

/-- Every recognized row starts at a separator. Ownership of the next
payload shifts the marker by one place. -/
def row (m : α) (v : List α) (lead : α) : List (List α × α) → Prop
  | [] => False
  | (u,c)::ps => (m = lead ∧ v <+: u) ∨ row m v c ps

theorem row_match (m : α) (v : List α) (hv : v ≠ [])
    (lead : α) (ps : List (List α × α))
    (ok : ∀ p ∈ ps, m ∉ p.1 ∧ p.2 ∉ v) :
    (m :: v <:+: lead :: spell ps) ↔ row m v lead ps := by
  induction ps generalizing lead with
  | nil => simp [spell, row, infix_cons_iff, cons_prefix_cons, hv]
  | cons p ps ih =>
    obtain ⟨u, c⟩ := p
    have hc : m ∉ u ∧ c ∉ v := ok (u,c) (by simp)
    have step : spell ((u,c)::ps) = u ++ c :: spell ps := by simp [spell]
    rw [step, infix_cons_iff, cons_prefix_cons, skip hc.1,
        ih c (fun p h => ok p (mem_cons_of_mem _ h)), row]
    exact or_congr (and_congr_right fun _ => ⟨before hc.2,
      fun h => h.trans (prefix_append _ _)⟩) Iff.rfl

theorem veto (m z lead : α) (ps : List (List α × α)) (ne : z ≠ m)
    (start : a ≠ lead)
    (ok : ∀ p ∈ ps, valid a x b p)
    (clean : ∀ p ∈ ps, m ∉ p.1 ∧ z ∉ p.1)
    (filler : row z (a :: x) lead ps) :
    Prescribed.ebf (lead :: spell ps) m (a :: x) b ↔
      row m ((a :: x) ++ [b]) lead ps ∧ ∃ c, (a :: x, c) ∈ ps := by
  have pos := row_match m ((a :: x) ++ [b]) (by simp) lead ps (by
    intro p hp
    obtain ⟨_, h1, h2, _⟩ := ok p hp
    exact ⟨(clean p hp).1, by simp only [mem_append, mem_singleton, not_or]; exact ⟨h1,h2⟩⟩)
  have alt := (row_match z (a :: x) (by simp) lead ps fun p hp =>
    ⟨(clean p hp).2, (ok p hp).2.1⟩).mpr filler
  have cut : ∀ d, ((a :: x) ++ [d] <:+: lead :: spell ps) ↔
      (a :: x) ++ [d] <:+: spell ps := by
    intro d
    rw [cons_append, infix_cons_iff, cons_prefix_cons]
    simp [start]
  unfold Prescribed.ebf
  rw [pos, ← fork ps ok]
  exact ⟨fun h => ⟨h.1, by
    obtain ⟨d,hd,hit⟩ := h.2.2
    exact ⟨d,hd,(cut d).mp hit⟩⟩, fun h =>
    ⟨h.1, ⟨z, ne, alt⟩, by
      obtain ⟨d,hd,hit⟩ := h.2
      exact ⟨d,hd,(cut d).mpr hit⟩⟩⟩

#print axioms row_match
#print axioms veto
end Tagged
