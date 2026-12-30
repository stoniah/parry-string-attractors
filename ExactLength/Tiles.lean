import Std

/-! Unique shared addresses for the four-coordinate negative-mask table.
    The second table is indexed by the complement of the column mask. -/
namespace MAWTiles

set_option autoImplicit false

abbrev Block := Fin 16

def left (x : Block) : List Nat :=
  match x.val with
  | 0 => [0, 1, 12]
  | 1 => [1, 7, 9]
  | 2 => [2, 7, 10]
  | 3 => [3, 7, 11]
  | 4 => [4, 6, 12]
  | 5 => [5, 7, 13]
  | 6 => [6, 14, 15]
  | 7 => [7]
  | 8 => [8, 11, 12]
  | 9 => [9, 11, 15]
  | 10 => [10, 14, 15]
  | 11 => [11, 15]
  | 12 => [12]
  | 13 => [13, 15]
  | 14 => [14, 15]
  | _ => [15]

def complement (x : Block) : List Nat :=
  match x.val with
  | 0 => [0]
  | 1 => [1]
  | 2 => [0, 2]
  | 3 => [1, 2, 3]
  | 4 => [0, 4]
  | 5 => [1, 4, 5]
  | 6 => [0, 2, 6]
  | 7 => [0, 6, 7]
  | 8 => [0, 8]
  | 9 => [0, 8, 9]
  | 10 => [0, 8, 10]
  | 11 => [1, 10, 11]
  | 12 => [12]
  | 13 => [9, 12, 13]
  | 14 => [2, 12, 14]
  | _ => [7, 12, 15]

def right (b : Block) := complement ⟨15 - b.val, by omega⟩

theorem sizes : ∀ a : Block,
    (left a).length ≤ 3 ∧ (right a).length ≤ 3 ∧
    (left a).Nodup ∧ (right a).Nodup ∧
    (left a).all (· < 16) ∧ (right a).all (· < 16) := by decide

def meet (a b : Block) := (left a).filter (· ∈ right b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem block : ∀ a b : Block,
    (meet a b).length = if a.val &&& b.val = 0 then 1 else 0 := by decide

/-- All tuples of shared digits. The empty tuple is one key. -/
def shared : List (Block × Block) → List (List Nat)
  | [] => [[]]
  | (a,b) :: ps => (meet a b).flatMap (fun d => (shared ps).map (d :: ·))

def compatible (v : List (Block × Block)) : Prop :=
  ∀ p ∈ v, p.1.val &&& p.2.val = 0

theorem shared_spec (v : List (Block × Block)) :
    (compatible v ∧ (shared v).length = 1) ∨ (¬ compatible v ∧ shared v = []) := by
  induction v with
  | nil => simp [compatible, shared]
  | cons ab v ih =>
    obtain ⟨a,b⟩ := ab
    have e := block a b
    by_cases h : a.val &&& b.val = 0
    · simp [h] at e
      obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp e
      rcases ih with ⟨ok,len⟩|⟨bad,empty⟩
      · left
        refine ⟨?_, by simp [shared, hd, len]⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact h
        · exact ok p hp
      · exact Or.inr ⟨fun k => bad (fun p hp => k p (List.mem_cons_of_mem _ hp)),
          by simp [shared, hd, empty]⟩
    · simp [h] at e
      exact Or.inr ⟨fun k => h (k (a,b) (by simp)), by simp [shared, e]⟩

#print axioms sizes
#print axioms block
#print axioms shared_spec
end MAWTiles
