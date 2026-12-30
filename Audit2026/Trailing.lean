import Std

/-! Suffix peeling used in rotation-index.md §2.
    Letters are ranks in Nat. Lexicographic order is Lean's List order.
    No assumption about where a candidate suffix begins. -/

namespace BBWTTrailing

abbrev Word := List Nat

local instance : Std.Irrefl (fun x y : Nat => x < y) := ⟨by intros; omega⟩
local instance : Std.Total (fun x y : Nat => ¬ x < y) := ⟨by intros; omega⟩
local instance : Std.Asymm (fun x y : Nat => x < y) := ⟨by intros; omega⟩
local instance : Std.Antisymm (fun x y : Nat => ¬ x < y) := ⟨by intros; omega⟩
local instance : Trans (fun x y : Nat => ¬ x < y) (fun x y : Nat => ¬ x < y)
    (fun x y : Nat => ¬ x < y) := ⟨by intros; omega⟩

def Lyndon (f : Word) : Prop :=
  f ≠ [] ∧ ∀ u : Word, u ≠ [] → u <:+ f → u ≠ f → f < u

/-- A nonempty suffix begins inside some factor. The remainder of that
    factor may be shorter than the query, even when all factors are Lyndon. -/
theorem firstTouch (fs : List Word) (s : Word) (hne : s ≠ []) (hs : s <:+ fs.flatten) :
    ∃ f ∈ fs, ∃ u : Word, u ≠ [] ∧ u <:+ f ∧ u <+: s := by
  induction fs with
  | nil =>
    obtain ⟨p, hp⟩ := hs
    exact (hne (List.append_eq_nil_iff.mp hp).2).elim
  | cons f fs ih =>
    obtain ⟨p, hp⟩ := hs
    rw [List.flatten_cons] at hp
    have later (h : s <:+ fs.flatten) :
        ∃ g ∈ f :: fs, ∃ u : Word, u ≠ [] ∧ u <:+ g ∧ u <+: s := by
      obtain ⟨g, hg, hu⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem f hg, hu⟩
    rcases List.append_eq_append_iff.mp hp with ⟨u, hf, hu⟩ | ⟨u, _, hu⟩
    · by_cases hz : u = []
      · subst u
        simp only [List.nil_append] at hu
        exact later (hu ▸ List.suffix_rfl)
      · exact ⟨f, by simp, u, hz, ⟨p, hf.symm⟩, ⟨fs.flatten, hu.symm⟩⟩
    · exact later ⟨u, hu.symm⟩

theorem suffixBound (fs : List Word) (s : Word) (hne : s ≠ []) (hs : s <:+ fs.flatten)
    (hl : ∀ f ∈ fs, Lyndon f) : ∃ f ∈ fs, f ≤ s := by
  obtain ⟨f, hf, u, hn, hu, hp⟩ := firstTouch fs s hne hs
  have hfu : f ≤ u := by
    by_cases h : u = f
    · exact List.le_iff_lt_or_eq.mpr (Or.inr h.symm)
    · exact List.le_of_lt ((hl f hf).2 u hn hu h)
  exact ⟨f, hf, List.le_trans hfu hp.le⟩

/-- A last factor dominated by all previous Lyndon factors is a least
    nonempty suffix. Here (fs ++ [v]).flatten is the source. -/
theorem leastSuffix (fs : List Word) (v : Word) (hv : Lyndon v)
    (h : ∀ f ∈ fs, Lyndon f ∧ v ≤ f) :
    v ≠ [] ∧ v <:+ (fs ++ [v]).flatten ∧
    ∀ s : Word, s ≠ [] → s <:+ (fs ++ [v]).flatten → v ≤ s := by
  have all : ∀ f ∈ fs ++ [v], Lyndon f ∧ v ≤ f := by
    intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with ha | rfl
    · exact h f ha
    · exact ⟨hv, List.le_iff_lt_or_eq.mpr (Or.inr rfl)⟩
  refine ⟨hv.1, ⟨fs.flatten, by simp⟩, ?_⟩
  intro s hn hs
  obtain ⟨f, hf, bound⟩ := suffixBound _ s hn hs (fun g hg => (all g hg).1)
  exact List.le_trans (all f hf).2 bound

/-- An alleged extra copy can cross any number of larger factors. -/
theorem noExtra (fs : List Word) (v : Word) (hv : v ≠ [])
    (h : ∀ f ∈ fs, Lyndon f ∧ v < f) : ¬ v <:+ fs.flatten := by
  intro hs
  obtain ⟨f, hf, bound⟩ := suffixBound _ v hv hs (fun g hg => (h g hg).1)
  exact bound (h f hf).2

def copies (v : Word) (m : Nat) := (List.replicate m v).flatten

theorem trailing (fs : List Word) (v : Word) (hv : v ≠ [])
    (h : ∀ f ∈ fs, Lyndon f ∧ v < f) (m : Nat) :
    copies v m <:+ fs.flatten ++ copies v m ∧
    ¬ copies v (m+1) <:+ fs.flatten ++ copies v m := by
  refine ⟨List.suffix_append _ _, ?_⟩
  rintro ⟨p, hp⟩
  rw [show copies v (m+1) = v ++ copies v m by simp [copies, List.replicate_succ],
      ← List.append_assoc] at hp
  exact noExtra fs v hv h ⟨p, List.append_cancel_right hp⟩

#print axioms firstTouch
#print axioms leastSuffix
#print axioms trailing
end BBWTTrailing
