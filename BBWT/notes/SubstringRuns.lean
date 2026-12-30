import Std

/-! Local certificates for the sampled run index in substring-runs.md.
    The input is a list of insertion blocks paired with the next survivor,
    and one final block. A missing predecessor contributes one at the first
    emitted letter. This also handles a completely empty residual. -/
namespace BBWTSubstringRuns

variable {α : Type} [DecidableEq α]

def changes (p : Option α) : List α → Nat
  | [] => 0
  | x :: xs => (if p = some x then 0 else 1) + changes (some x) xs

def expand (tail : List α) : List (List α × α) → List α
  | [] => tail
  | (block, x) :: xs => block ++ x :: expand tail xs

theorem splitCost (p : Option α) (block : List α) (x : α) (ys : List α) :
    changes p (block ++ x :: ys) =
      changes p (block ++ [x]) + changes (some x) ys := by
  induction block generalizing p with
  | nil => simp [changes]
  | cons y block ih => simp [changes, ih, Nat.add_assoc]

/-- Difference relative to the old edge at each gap. -/
def delta (tail : List α) (p : Option α) : List (List α × α) → Int
  | [] => changes p tail
  | (block, x) :: xs =>
    (changes p (block ++ [x]) : Int) - changes p [x] + delta tail (some x) xs

theorem insertions (tail : List α) (p : Option α) (xs : List (List α × α)) :
    (changes p (expand tail xs) : Int) =
      changes p (xs.map Prod.snd) + delta tail p xs := by
  induction xs generalizing p with
  | nil => simp [expand, changes, delta]
  | cons a xs ih =>
    obtain ⟨b, x⟩ := a
    rw [expand, splitCost, Int.natCast_add, ih, delta, List.map_cons]
    simp only [changes]
    omega

/-- Two completions of the same residual word. -/
theorem transfer (a b : List α) (xs ys : List (List α × α))
    (h : xs.map Prod.snd = ys.map Prod.snd) :
    (changes none (expand b ys) : Int) =
      changes none (expand a xs) - delta a none xs + delta b none ys := by
  rw [insertions, insertions, h]
  omega

/-- Sampling only after an overflow pays for every extra cut. -/
def sweep (budget used : Nat) : List Nat → Nat × Nat
  | [] => (0, used)
  | c :: cs =>
    if used+c > budget then
      let z := sweep budget 0 cs
      (z.1+1, z.2)
    else sweep budget (used+c) cs

theorem charge (budget used : Nat) (cs : List Nat) (h : used ≤ budget) :
    (sweep budget used cs).1 * (budget+1) + (sweep budget used cs).2 ≤ used + cs.sum ∧
    (sweep budget used cs).2 ≤ budget := by
  induction cs generalizing used with
  | nil => simp [sweep, h]
  | cons c cs ih =>
    rw [sweep, List.sum_cons]
    split
    · have hp := ih 0 (Nat.zero_le _)
      simp only [Nat.succ_mul]
      omega
    · have hp := ih (used+c) (by omega)
      omega

/-- An unmarked predecessor and the whole length-d context are internal. -/
theorem internal (a b i d : Nat) (ha : a ≤ i)
    (h : ¬ (i = a ∨ max a (b+1-d) ≤ i)) :
    a ≤ i-1 ∧ i+d ≤ b := by omega

theorem window (start l r w n : Nat) (hs : start ≤ l) (hl : l < start+w)
    (hr : l < r) (hn : r ≤ n) (hw : r-l ≤ w) (hm : w ≤ 2*(r-l)) :
    r ≤ min n (start+2*w) ∧ min n (start+2*w)-start ≤ 4*(r-l) := by omega

#print axioms transfer
#print axioms charge
#print axioms internal
#print axioms window
end BBWTSubstringRuns
