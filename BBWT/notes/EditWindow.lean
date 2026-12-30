import Std

/-! Local lemmas for edit-window.md. Pre-Lyndon factorization and the
    asymptotic bounds are hand proofs. -/
namespace EditWindow
variable {α : Type}

def copies (w : List α) : Nat → List α
  | 0 => []
  | k+1 => w ++ copies w k

theorem shift (a b : List α) (m : Nat) :
    b ++ copies (a++b) m = copies (b++a) m ++ b := by
  induction m with
  | zero => simp [copies]
  | succ k ih =>
    simp only [copies, List.append_assoc] at *
    rw [ih]

-- A row of v = a ++ b has b left in this copy, then m full copies,
-- then the clipped remainder z. The periodic rotation still reads it all.
theorem clipped (a b z : List α) (m : Nat) (pref : z <+: a++b) :
    b ++ copies (a++b) m ++ z <+: copies (b++a) (m+2) := by
  obtain ⟨r, hr⟩ := pref
  refine ⟨r ++ a, ?_⟩
  rw [List.append_assoc, ← List.append_assoc z, hr]
  have addOne (w : List α) (k : Nat) : copies w k ++ w = copies w (k+1) := by
    induction k with
    | zero => simp [copies]
    | succ j ih =>
      rw [copies, List.append_assoc, ih]
      rfl
  rw [← List.append_assoc, List.append_assoc b, addOne, shift, List.append_assoc, addOne]

inductive Clip : List α → Nat → Prop
  | nil : Clip [] 0
  | block {v z : List α} {k m : Nat} :
      z.length < v.length → Clip z k → Clip (v ++ copies v m ++ z) (k+1)

-- Only lengths matter for counting possible changes of predecessors.
theorem blocks {w : List α} {k : Nat} (h : Clip w k) : 2^k ≤ w.length+1 := by
  induction h with
  | nil => simp
  | block short _ ih =>
    rw [Nat.pow_succ, List.length_append, List.length_append]
    omega

def changes : List Nat → Nat
  | x :: y :: xs => (if x = y then 0 else 1) + changes (y :: xs)
  | _ => 0

theorem ones (k : Nat) (t : List Nat) :
    changes (List.replicate (k+1) 1 ++ t) = changes (1 :: t) := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append]
    rw [List.replicate_succ, List.cons_append]
    rw [List.replicate_succ, List.cons_append] at ih
    simpa [changes] using ih

-- Squeezing a 1 between the zeros in an interval with positive flanks.
theorem gain (k : Nat) (xs : List Nat) :
    changes (List.replicate (k+1) 1 ++ [0,1,0] ++ List.replicate (k+1) 1 ++ xs) =
    changes (List.replicate (k+2) 1 ++ [0,0] ++ List.replicate (k+1) 1 ++ xs) + 2 := by
  simp only [List.append_assoc, ones]
  simp [List.replicate_succ, changes] <;> omega

-- A finite check of the displayed C_6 and C_6 c in the append literature.
-- Check strict minimality among rotations, then read the sorted last column.
def smallExample : List Nat := "aaaabbbbbbaabbaaabbababbbaaabbbabaabbbbaaabbbbabaaabbbbbaaabbbbbab".toList.map Char.toNat

def put (w : List Nat) : List (List Nat) → List (List Nat)
  | [] => [w]
  | x :: xs => if w < x then w :: x :: xs else x :: put w xs

def exampleProfile (w : List Nat) : Bool × Nat :=
  let others := (List.range (w.length-1)).map fun j => w.drop (j+1) ++ w.take (j+1)
  let sorted := (w :: others).foldr put []
  (others.all (fun r => decide (w < r)), 1 + changes (sorted.map fun r => r.getLast?.getD 0))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checkExample : exampleProfile smallExample = (true, 24) ∧
    exampleProfile (smallExample ++ ['c'.toNat]) = (true, 34) := by
  decide +kernel

#print axioms checkExample
#print axioms clipped
#print axioms blocks
#print axioms gain
end EditWindow
