import Std

/-! Local lemmas for the separate CDAWG construction.
    A vertex is encoded by the list of tree edges from the root. -/
namespace Separate
open List
variable {α : Type} {t x y z : List α}

/-- Two vertices on the path to z are ordered by depth. -/
theorem along (ht : t <+: z) (hx : x <+: z) :
    t <+: x ↔ t.length ≤ x.length := by
  refine ⟨IsPrefix.length_le, fun h => ?_⟩
  rcases prefix_or_prefix_of_prefix ht hx with h' | h'
  · exact h'
  · rw [h'.eq_of_length_le h]
    exact ⟨[], by simp⟩

/-- At the child y of x, a packet with anchor z and inclusive top t
    contributes precisely when z lies below y and the top passes the cutoff. -/
theorem cutoff (ht : t <+: z) (hxy : x <+: y) (step : y.length = x.length + 1) :
    (y <+: z ∧ ¬ y <+: t) ↔ (y <+: z ∧ t <+: x) := by
  constructor
  · rintro ⟨hz, hn⟩
    rw [along hz ht] at hn
    exact ⟨hz, (along ht (hxy.trans hz)).mpr (by omega)⟩
  · rintro ⟨hz, hx⟩
    exact ⟨hz, fun hy => by have := (hy.trans hx).length_le; omega⟩

variable [DecidableEq α]

def weight (y z : List α) : Nat := if y <+: z then 1 else 0

/-- Subtree summation of the two endpoint updates gives exactly the
    number of hits in the clipped range at x. Multiplicities are allowed. -/
theorem difference (step : y.length = x.length + 1)
    (ps : List (List α × List α)) (valid : ∀ p ∈ ps, p.1 <+: p.2) :
    (ps.map (fun p => weight y p.2)).sum =
    (ps.map (fun p => weight y p.1)).sum +
    (ps.filter (fun p => decide (y <+: p.2 ∧ p.1.length ≤ x.length))).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ht := valid p (by simp)
    have rest := ih (fun q h => valid q (by simp [h]))
    by_cases h : y <+: p.2
    · have eq := along h ht
      by_cases h' : y <+: p.1
      · have small : ¬ p.1.length ≤ x.length := by have := eq.mp h'; omega
        simp only [map_cons, sum_cons, filter_cons, h, h', small, weight, if_true,
          and_false, decide_false, Bool.false_eq_true, if_false] at rest ⊢
        omega
      · have small : p.1.length ≤ x.length := by rw [eq] at h'; omega
        simp [h, h', small, weight] at rest ⊢
        omega
    · have h' : ¬ y <+: p.1 := fun k => h (k.trans ht)
      simp [h, h', weight] at rest ⊢
      omega

/-- Every useful pair has an explicit endpoint. -/
theorem endpoint {ι : Type} (rev L R : ι → Prop) (A B : Prop)
    (left : ∀ i, rev i → L i → A) (right : ∀ i, ¬ rev i → R i → B)
    (i : ι) (hl : L i) (hr : R i) : A ∨ B := by
  by_cases h : rev i
  · exact .inl (left i h hl)
  · exact .inr (right i h hr)

/-- One document bit of a packet. The forced cell and every missing
    cell can be handled without inspecting other letters in the packet. -/
theorem packet {β : Type} (L E : Prop) (R F : β → Prop) (c : β)
    (forced : ∀ b, F b ↔ L ∧ b = c) (b : β) :
    ((L ∧ R b ∧ ¬ F b) ↔ L ∧ R b ∧ b ≠ c) ∧
    ((F b ∧ E) ↔ L ∧ E ∧ b = c) := by
  rw [forced]
  exact ⟨⟨fun ⟨l,r,h⟩ => ⟨l,r,fun e => h ⟨l,e⟩⟩,
          fun ⟨l,r,h⟩ => ⟨l,r,fun u => h u.2⟩⟩,
         ⟨fun ⟨⟨l,e⟩,s⟩ => ⟨l,s,e⟩, fun ⟨l,s,e⟩ => ⟨⟨l,e⟩,s⟩⟩⟩

#print axioms along
#print axioms cutoff
#print axioms difference
#print axioms endpoint
#print axioms packet
end Separate
