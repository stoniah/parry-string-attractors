import Audit2026.Context

/-! A capped potential for all depths at once. Zero is a distinguished
filler. The hypothesis only restricts observed contexts containing at
least s nonzero letters. -/
namespace RareContext
open AuditContext

def marks : List Nat → Nat
  | [] => 0
  | a :: u => (if a = 0 then 0 else 1) + marks u

variable {X : Type} (shift : X → X) (label : X → Nat)
    (xs : List X) (s c : Nat)

def rare : Prop := ∀ d x, x ∈ xs → s ≤ marks (key shift label d x) →
  mass shift label xs d (key shift label d x) ≤ c

def credit (d : Nat) (u : List Nat) : Nat :=
  (s - marks u) + min c.log2 (mass shift label xs d u).log2

def bank (d : Nat) : Nat :=
  count (fun x => credit shift label xs s c d (key shift label d x)) xs

theorem shrink {child parent : Nat} (pos : 0 < child) (small : 2*child ≤ parent) :
    1 + child.log2 ≤ parent.log2 := by
  apply Nat.le_of_not_gt
  intro ht
  have z := (Nat.log2_lt (n := parent) (k := child.log2+1) (by omega)).mp (by omega)
  rw [Nat.pow_succ] at z
  have := Nat.log2_self_le (n := child) (by omega)
  omega

theorem pay (hs : (xs.map shift).Perm xs) (cap : rare shift label xs s c)
    (d : Nat) (p : Guess) (h : modal shift label xs d p) :
    error shift label xs d p + bank shift label xs s c (d+1) ≤
      bank shift label xs s c d := by
  let q : Guess := fun u => if s ≤ marks u then p u else 0
  apply Nat.le_trans (Nat.add_le_add_right (modalBest shift label xs d p h q) _)
  unfold error bank
  rw [← shiftCount shift (wrong shift label d q) xs hs,
      ← shiftCount shift (fun x => credit shift label xs s c d (key shift label d x)) xs hs]
  apply sumPair
  intro x hx
  have hmem : shift x ∈ xs := hs.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have pos : 0 < mass shift label xs (d+1) (key shift label (d+1) x) :=
    positive _ xs x hx (by simp)
  unfold credit
  rw [key, extendMass shift label xs hs] at pos ⊢
  let u := key shift label d (shift x)
  let a := label (shift x)
  let child := votes shift label xs d u a
  let parent := mass shift label xs d u
  change 0 < child at pos
  have le : child + count (fun _ => 0) xs ≤ parent := by
    apply sumPair
    intro y _
    split <;> split <;> simp_all
  have mono := reduceLog parent child pos (by omega)
  change (if a = q u then 0 else 1) +
    ((s - marks (a :: u)) + min c.log2 child.log2) ≤ (s - marks u) + min c.log2 parent.log2
  rw [marks]
  by_cases enough : s ≤ marks u
  · have bounded : parent ≤ c := cap d (shift x) hmem enough
    have := reduceLog c parent (by omega) bounded
    simp only [q, if_pos enough]
    by_cases good : a = p u
    · rw [if_pos good]
      omega
    · have h2 : 2 * child ≤ parent := half shift label xs d p h (shift x) good
      have := shrink pos h2
      rw [if_neg good]
      omega
  · simp only [q, if_neg enough]
    split <;> omega

def cumulative (p : Nat → Guess) : Nat → Nat
  | 0 => 0
  | d+1 => cumulative p d + error shift label xs d (p d)

theorem bound (hs : (xs.map shift).Perm xs) (cap : rare shift label xs s c)
    (p : Nat → Guess) (hm : ∀ d, modal shift label xs d (p d)) (D : Nat) :
    cumulative shift label xs p D ≤ xs.length * (s + c.log2) := by
  have init : bank shift label xs s c 0 ≤ xs.length * (s + c.log2) := by
    have aux (ys : List X) : count
        (fun x => credit shift label xs s c 0 (key shift label 0 x)) ys ≤
        ys.length * (s + c.log2) := by
      induction ys with
      | nil => simp [count]
      | cons x ys ih =>
        rw [count, List.length_cons, Nat.succ_mul]
        have e : credit shift label xs s c 0 (key shift label 0 x) ≤ s + c.log2 := by
          unfold credit
          omega
        omega
    exact aux xs
  suffices cumulative shift label xs p D + bank shift label xs s c D ≤
      xs.length * (s + c.log2) by omega
  induction D with
  | zero => simpa [cumulative] using init
  | succ d ih =>
    have := pay shift label xs s c hs cap d (p d) (hm d)
    rw [cumulative]
    omega

#print axioms bound
end RareContext
