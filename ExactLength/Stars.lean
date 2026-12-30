import ExactLength.Contexts

/-! A pointwise proof of the negative-table reduction for a fixed aXb.
The grouping may overlap. Only the stated veto coverage and constancy
of one support per star matter. Prefix selection and resource bounds
are separate from these statements. -/

namespace LocalContexts.Stars

set_option autoImplicit false
open Classical

variable {ι α : Type}

/-- Count contributing documents, including repeated records. -/
noncomputable def hits (P : ι → Prop) (s : List ι) :=
  s.countP (fun i => decide (P i))

theorem equality {P Q : ι → Prop} (sub : ∀ i, P i → Q i) (s : List ι) :
    hits P s = hits Q s ↔ ∀ i ∈ s, Q i → P i := by
  induction s with
  | nil => simp [hits]
  | cons a t ih =>
    have le : hits P t ≤ hits Q t := by
      apply List.countP_mono_left
      intro i _ h
      simpa using sub i (of_decide_eq_true h)
    have h₁ : hits P (a :: t) = hits P t + if P a then 1 else 0 := by
      simp [hits, List.countP_cons]
    have h₂ : hits Q (a :: t) = hits Q t + if Q a then 1 else 0 := by
      simp [hits, List.countP_cons]
    rw [h₁, h₂]
    simp only [List.forall_mem_cons, ← ih]
    by_cases q : Q a
    · by_cases p : P a
      · simp [p, q]
      · simp [p, q]
        omega
    · have p : ¬ P a := fun h => q (sub a h)
      simp [p, q]

/-- At this cell, U denotes the support shared across a group, V the other.
F is a real present pair. -/
theorem merge {U V F : ι → Prop} (s : List ι)
    (same : ∀ i ∈ s, ∀ j ∈ s, U i → U j)
    (present : ∀ i, F i → V i) :
    ((∃ i ∈ s, U i) ∧ (∃ i ∈ s, V i) ∧ hits F s ≠ hits V s) ↔
    ∃ i ∈ s, U i ∧ V i ∧ ¬ F i := by
  constructor
  · rintro ⟨⟨a, ha, ua⟩, _, bad⟩
    apply Classical.byContradiction
    intro no
    apply bad
    exact (equality present s).mpr (fun i hi vi => Classical.byContradiction
      (fun fi => no ⟨i, hi, same a ha i hi ua, vi, fi⟩))
  · rintro ⟨i, hi, ui, vi, fi⟩
    exact ⟨⟨i, hi, ui⟩, ⟨i, hi, vi⟩,
      fun h => fi ((equality present s).mp h i hi vi)⟩

structure Group (ι : Type) where
  members : List ι
  right : Bool

variable (docs : ι → List α) (a : α) (x : List α) (b : α)

def sharedSide (g : Group ι) (i : ι) : Prop :=
  if g.right then x ++ [b] <:+: docs i else a :: x <:+: docs i

def varyingSide (g : Group ι) (i : ι) : Prop :=
  if g.right then a :: x <:+: docs i else x ++ [b] <:+: docs i

def present (i : ι) : Prop := a :: (x ++ [b]) <:+: docs i

def overlap (g : Group ι) : Prop :=
  (∃ i ∈ g.members, sharedSide docs a x b g i) ∧
  (∃ i ∈ g.members, varyingSide docs a x b g i)

def cleared (g : Group ι) : Prop :=
  hits (present docs a x b) g.members = hits (varyingSide docs a x b g) g.members

def star (g : Group ι) : Prop :=
  ∀ i ∈ g.members, ∀ j ∈ g.members,
    sharedSide docs a x b g i → sharedSide docs a x b g j

theorem group_veto (g : Group ι) (h : star docs a x b g) :
    (overlap docs a x b g ∧ ¬ cleared docs a x b g) ↔
    ∃ i ∈ g.members, maw (docs i) a x b := by
  have sub : ∀ i, present docs a x b i → varyingSide docs a x b g i := by
    intro i p
    have hc := full.mpr p
    unfold varyingSide
    split
    · exact row.mp ⟨_, hc⟩
    · exact column.mp ⟨_, hc⟩
  unfold overlap cleared
  rw [and_assoc, merge g.members h sub]
  cases g with
  | mk s right =>
    cases right <;>
      simp [sharedSide, varyingSide, present, maw, and_left_comm, and_comm, and_assoc]

/-- Positives and directly processed negatives retain their literal tests.
For the remaining negatives the output is either a disjoint pair or a
touched exception whose every overlap is cleared. -/
theorem selected (pos direct : ι → Prop) (groups : List (Group ι))
    (valid : ∀ g ∈ groups, star docs a x b g)
    (partition : ∀ i, ¬ pos i ↔ direct i ∨ ∃ g ∈ groups, i ∈ g.members) :
    (∀ i, pos i ↔ maw (docs i) a x b) ↔
    (∀ i, pos i → maw (docs i) a x b) ∧
    (∀ i, direct i → ¬ maw (docs i) a x b) ∧
    ((¬ ∃ g ∈ groups, overlap docs a x b g) ∨
      ((∃ g ∈ groups, overlap docs a x b g) ∧
       ∀ g ∈ groups, overlap docs a x b g → cleared docs a x b g)) := by
  constructor
  · intro h
    refine ⟨fun i => (h i).mp, fun i d m => (partition i).mpr (.inl d) ((h i).mpr m), ?_⟩
    by_cases some : ∃ g ∈ groups, overlap docs a x b g
    · right
      refine ⟨some, ?_⟩
      intro g hg ov
      apply Classical.byContradiction
      intro nc
      obtain ⟨i, hi, m⟩ := (group_veto docs a x b g (valid g hg)).mp ⟨ov, nc⟩
      exact (partition i).mpr (.inr ⟨g, hg, hi⟩) ((h i).mpr m)
    · exact .inl some
  · rintro ⟨yes, no, rest⟩ i
    refine ⟨yes i, ?_⟩
    intro m
    apply Classical.byContradiction
    intro np
    rcases (partition i).mp np with d | ⟨g, hg, hi⟩
    · exact no i d m
    obtain ⟨ov, nc⟩ := (group_veto docs a x b g (valid g hg)).mpr ⟨i, hi, m⟩
    rcases rest with none | ⟨_, all⟩
    · exact none ⟨g, hg, ov⟩
    · exact nc (all g hg ov)

#print axioms equality
#print axioms merge
#print axioms group_veto
#print axioms selected

/-- A synthetic record for one particular cell. 'excepted' means a real
exception inside its rectangle, never the equality of two zero counts
outside it. These definitions support any finite sequence of folds. -/
structure Record (ι : Type) where
  ids : List ι
  left : Prop
  right : Prop
  excepted : Prop

def validRecord (r : Record ι) : Prop :=
  (r.excepted → r.left ∧ r.right) ∧
  ((r.left ∧ r.right ∧ ¬ r.excepted) ↔ ∃ i ∈ r.ids, maw (docs i) a x b)

def initial (i : ι) : Record ι :=
  ⟨[i], a :: x <:+: docs i, x ++ [b] <:+: docs i, present docs a x b i⟩

theorem initial_ok (i : ι) :
    validRecord docs a x b (initial docs a x b i) := by
  constructor
  · intro p
    have hc := full.mpr p
    exact ⟨row.mp ⟨_, hc⟩, column.mp ⟨_, hc⟩⟩
  · simp [maw, initial, present]

def fixed (right : Bool) (r : Record ι) := if right then r.right else r.left
def other (right : Bool) (r : Record ι) := if right then r.left else r.right

def fold (right : Bool) (s : List (Record ι)) : Record ι :=
  let L := ∃ r ∈ s, r.left
  let R := ∃ r ∈ s, r.right
  ⟨s.flatMap Record.ids, L, R, L ∧ R ∧ hits Record.excepted s = hits (other right) s⟩

theorem fold_ok (side : Bool) (s : List (Record ι))
    (ok : ∀ r ∈ s, validRecord docs a x b r)
    (same : ∀ i ∈ s, ∀ j ∈ s, fixed side i → fixed side j) :
    validRecord docs a x b (fold side s) := by
  let F : Record ι → Prop := fun r => r.excepted ∧ other side r
  have sub : ∀ r, F r → other side r := fun _ h => h.2
  have starEq := merge s same sub
  have eq : hits F s = hits Record.excepted s := by
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    refine ⟨fun h => h.1, fun p => ⟨p, ?_⟩⟩
    have t := (ok r hr).1 p
    unfold other
    split
    · exact t.1
    · exact t.2
  rw [eq] at starEq
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · have key :
        ((fold side s).left ∧ (fold side s).right ∧ ¬ (fold side s).excepted) ↔
        (∃ i ∈ s, fixed side i ∧ other side i ∧ ¬ F i) := by
      rw [← starEq]
      have aux (l r e : Prop) : (l ∧ r ∧ ¬ (l ∧ r ∧ e)) ↔ l ∧ r ∧ ¬ e :=
        ⟨fun h => ⟨h.1, h.2.1, fun z => h.2.2 ⟨h.1,h.2.1,z⟩⟩,
         fun h => ⟨h.1, h.2.1, fun z => h.2.2 z.2.2⟩⟩
      cases side
      · exact aux _ _ _
      · conv =>
          rhs
          rw [and_left_comm]
        exact aux _ _ _
    rw [key]
    constructor
    · rintro ⟨r, hr, l, u, f⟩
      have veto : r.left ∧ r.right ∧ ¬ r.excepted := by
        have no : ¬ r.excepted := fun p => f ⟨p, u⟩
        cases side
        · exact ⟨l, u, no⟩
        · exact ⟨u, l, no⟩
      obtain ⟨i, hi, h⟩ := (ok r hr).2.mp veto
      exact ⟨i, List.mem_flatMap.mpr ⟨r, hr, hi⟩, h⟩
    · rintro ⟨i, hi, h⟩
      obtain ⟨r, hr, hir⟩ := List.mem_flatMap.mp hi
      obtain ⟨l, u, f⟩ := (ok r hr).2.mpr ⟨i, hir, h⟩
      refine ⟨r, hr, ?_, ?_, fun p => f p.1⟩ <;> cases side <;> assumption

#print axioms initial_ok
#print axioms fold_ok

end LocalContexts.Stars
