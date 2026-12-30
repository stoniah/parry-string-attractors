import BBWT.notes.SubstringRuns

/-! Prefix transfer and the two sampling rules for output-runs.md.
    The input lists contain one insertion block paired with each survivor.
    The last, possibly partial, block is the visible part of the next gap. -/
namespace BBWTOutput
open BBWTSubstringRuns
variable {α : Type} [DecidableEq α]

def finalLetter (p : Option α) : List α → Option α
  | [] => p
  | x :: xs => finalLetter (some x) xs

theorem appendCost (p : Option α) (a b : List α) :
    changes p (a ++ b) = changes p a + changes (finalLetter p a) b := by
  induction a generalizing p with
  | nil => simp [changes, finalLetter]
  | cons x xs ih => simp [changes, finalLetter, ih, Nat.add_assoc]

/-- Clipping off the left context starts a run at the first included slot. -/
theorem clipped (a b : List α) (x : α) :
    changes none (x :: b) + changes none (a ++ [x]) =
      1 + changes none (a ++ x :: b) := by
  rw [splitCost none a x b]
  simp [changes]
  omega

omit [DecidableEq α] in
theorem expandAppend (xs : List (List α × α)) (a b : List α) :
    expand (a ++ b) xs = expand a xs ++ b := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨block, x⟩ := head
    simp [expand, ih]

omit [DecidableEq α] in
theorem lastSurvivor (p : Option α) (xs : List (List α × α)) :
    finalLetter p (expand [] xs) = finalLetter p (xs.map Prod.snd) := by
  induction xs generalizing p with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨block, x⟩ := head
    simp only [expand, List.map_cons, finalLetter]
    induction block generalizing p with
    | nil => simp [finalLetter, ih]
    | cons y ys h => simp [finalLetter, h]

/-- A prefix containing all blocks through the s-th survivor, then a possibly
    incomplete block, never needs to inspect the following survivor. -/
theorem prefixTransfer (xs ys : List (List α × α)) (visible : List α)
    (same : xs.map Prod.snd = ys.map Prod.snd) :
    (changes none (expand visible ys) : Int) =
      changes none (expand [] xs) - delta [] none xs + delta [] none ys +
        changes (finalLetter none (ys.map Prod.snd)) visible := by
  have split : expand visible ys = expand [] ys ++ visible :=
    expandAppend ys [] visible
  rw [split, appendCost, lastSurvivor, Int.natCast_add, transfer [] [] xs ys same]

def extras : List (List α × α) → Nat
  | [] => 0
  | (block, _) :: xs => block.length + extras xs

omit [DecidableEq α] in
theorem prefixSize (xs : List (List α × α)) (tail : List α) :
    (expand tail xs).length = xs.length + extras xs + tail.length := by
  induction xs with
  | nil => simp [expand, extras]
  | cons head xs ih =>
    obtain ⟨block, x⟩ := head
    simp only [expand, extras, List.length_append, List.length_cons, ih]
    omega

/-- Time and source thresholds count the events already processed.
    Even when rounding splits equal coordinates this local certificate holds. -/
def live (a b i t y : Nat) := a < t ∧ t ≤ b ∧ i < y

theorem touched (a b i s t u y : Nat) (hs : s ≤ t) (hu : u ≤ y)
    (h : ¬ (live a b i s u ↔ live a b i t y)) :
    (s ≤ a ∧ a < t) ∨ (s ≤ b ∧ b < t) ∨ (u ≤ i ∧ i < y) := by
  unfold live at h
  omega

/-- Once a position is strictly left of a monotone end, it stays so. -/
theorem monotonePath (f : Nat → Nat) (n i first : Nat)
    (mono : ∀ a b, a ≤ b → b < n → f a ≤ f b)
    (early : ∀ a < first, a < n → f a ≤ i)
    (hit : first < n → i < f first) (t a b : Nat) (ht : t < n) :
    (a ≤ t ∧ t < b ∧ i < f t) ↔ (max a first ≤ t ∧ t < b) := by
  constructor
  · intro h
    by_cases hw : t < first
    · have := early t hw ht
      omega
    · omega
  · intro h
    have := mono first t (by omega) ht
    have := hit (by omega)
    omega

#print axioms clipped
#print axioms prefixTransfer
#print axioms prefixSize
#print axioms touched
#print axioms monotonePath
end BBWTOutput
