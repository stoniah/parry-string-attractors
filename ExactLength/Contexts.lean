import Std

/-! Local extension tables, exact target selection and the split into buckets.
    Positions outside a document are represented by none. -/
namespace LocalContexts
open List
variable {α ι : Type} {s x : List α} {a b : α}

def cell (s x : List α) (l r : Option α) : Prop :=
  ∃ pre post, pre ++ x ++ post = s ∧ pre.getLast? = l ∧ post.head? = r

def center (s x : List α) : Prop :=
  ∃ l r l' r', cell s x l r ∧ cell s x l' r' ∧ l ≠ l' ∧ r ≠ r'

def maw (s : List α) (a : α) (x : List α) (b : α) : Prop :=
  a :: x <:+: s ∧ x ++ [b] <:+: s ∧ ¬ a :: (x ++ [b]) <:+: s

theorem row : (∃ r, cell s x (some a) r) ↔ a :: x <:+: s := by
  constructor
  · rintro ⟨_, pre, post, h, ha, _⟩
    obtain ⟨u, rfl⟩ := getLast?_eq_some_iff.mp ha
    exact ⟨u, post, by simpa [append_assoc] using h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨v.head?, u ++ [a], v, by simpa [append_assoc] using h, getLast?_concat, rfl⟩

theorem column : (∃ l, cell s x l (some b)) ↔ x ++ [b] <:+: s := by
  constructor
  · rintro ⟨_, pre, post, h, _, hb⟩
    obtain ⟨v, rfl⟩ := head?_eq_some_iff.mp hb
    exact ⟨pre, v, by simpa [append_assoc] using h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u.getLast?, u, b :: v, by simpa [append_assoc] using h, rfl, rfl⟩

theorem full : cell s x (some a) (some b) ↔ a :: (x ++ [b]) <:+: s := by
  constructor
  · rintro ⟨pre, post, h, ha, hb⟩
    obtain ⟨u, rfl⟩ := getLast?_eq_some_iff.mp ha
    obtain ⟨v, rfl⟩ := head?_eq_some_iff.mp hb
    exact ⟨u, v, by simpa [append_assoc] using h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u ++ [a], b :: v, by simpa [append_assoc] using h, getLast?_concat, rfl⟩

theorem table : maw s a x b ↔
    (∃ r, cell s x (some a) r) ∧ (∃ l, cell s x l (some b)) ∧
    ¬ cell s x (some a) (some b) := by
  rw [row, column, full]
  rfl

theorem localCenter (h : maw s a x b) : center s x := by
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩, miss⟩ := table.mp h
  exact ⟨some a, r, l, some b, hr, hl, fun e => miss (e.symm ▸ hl),
    fun e => miss (e ▸ hr)⟩

/-- Only records at local centers can veto a positive candidate. -/
theorem target (docs : ι → List α) (pos : ι → Prop) :
    (∀ i, pos i ↔ maw (docs i) a x b) ↔
    (∀ i, pos i → center (docs i) x ∧ maw (docs i) a x b) ∧
    (∀ i, ¬ pos i → center (docs i) x →
      (∃ r, cell (docs i) x (some a) r) → (∃ l, cell (docs i) x l (some b)) →
      cell (docs i) x (some a) (some b)) := by
  constructor
  · intro h
    refine ⟨fun i p => ⟨localCenter ((h i).mp p), (h i).mp p⟩, ?_⟩
    intro i hn _ hl hr
    exact Classical.byContradiction fun hf => hn ((h i).mpr (table.mpr ⟨hl, hr, hf⟩))
  · rintro ⟨hp, hn⟩ i
    refine ⟨fun p => (hp i p).2, fun w => ?_⟩
    obtain ⟨l, r, f⟩ := table.mp w
    exact Classical.byContradiction fun n => f (hn i n (localCenter w) l r)

def rowCopy (H A U V : ι → Prop) : Prop :=
  U = (fun i => H i ∧ A i) ∧ ∀ i, V i → ¬ H i ∧ ¬ A i

def colCopy (H B U V : ι → Prop) : Prop :=
  V = (fun i => ¬ H i ∧ B i) ∧ ∀ i, U i → H i ∧ ¬ B i

theorem commonBucket (H A B U V : ι → Prop) :
    rowCopy H A U V ∧ colCopy H B U V ↔
    (∀ i, ¬ (A i ∧ B i)) ∧ U = (fun i => H i ∧ A i) ∧ V = (fun i => ¬ H i ∧ B i) := by
  constructor
  · rintro ⟨⟨rfl, f⟩, rfl, g⟩
    refine ⟨?_, rfl, rfl⟩
    rintro i ⟨a', b'⟩
    by_cases h : H i
    · exact (g i ⟨h, a'⟩).2 b'
    · exact (f i ⟨h, b'⟩).2 a'
  · rintro ⟨disj, rfl, rfl⟩
    exact ⟨⟨rfl, fun i v => ⟨v.1, fun a' => disj i ⟨a', v.2⟩⟩⟩,
      rfl, fun i u => ⟨u.1, fun b' => disj i ⟨u.2, b'⟩⟩⟩

end LocalContexts
