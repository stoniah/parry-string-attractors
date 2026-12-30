import Std

/-! A finite collection of periodic rows. The list can contain repeated
states. The shift preserves its multiplicities. At x, emit label x and
read the context starting at shift x. There is no assumption on primitivity,
the number of cycles, loss refinement or halving. -/
namespace AuditContext

variable {X : Type} (shift : X → X) (label : X → Nat)
abbrev Guess := List Nat → Nat

def key : Nat → X → List Nat
  | 0, _ => []
  | d+1, x => label (shift x) :: key d (shift x)

theorem takeKey (d : Nat) (x : X) :
    (key shift label (d+1) x).take d = key shift label d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [key, List.take_succ_cons, ih, key]

def count (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: xs => f x + count f xs

theorem reindex (f : X → Nat) {xs ys : List X} (hp : xs.Perm ys) :
    count f xs = count f ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [count, ih]
  | swap => simp only [count]; omega
  | trans _ _ h g => exact h.trans g

theorem shiftCount (f : X → Nat) (xs : List X) (h : (xs.map shift).Perm xs) :
    count (fun x => f (shift x)) xs = count f xs := by
  refine Eq.trans ?_ (reindex f h)
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, count, ih]

theorem sumPair (f g k : X → Nat) (xs : List X)
    (h : ∀ x ∈ xs, f x + g x ≤ k x) :
    count f xs + count g xs ≤ count k xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp only [count]
    omega

theorem positive (f : X → Nat) (xs : List X) (x : X) (hx : x ∈ xs) (pos : 0 < f x) :
    0 < count f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [count]
    rcases List.mem_cons.mp hx with same | mem
    · subst y
      omega
    · have := ih mem
      omega

def wrong (d : Nat) (p : Guess) (x : X) :=
  if label x = p (key shift label d x) then 0 else 1

def error (xs : List X) (d : Nat) (p : Guess) := count (wrong shift label d p) xs

def best (xs : List X) (d : Nat) (p : Guess) : Prop :=
  ∀ q, error shift label xs d p ≤ error shift label xs d q

def mass (xs : List X) (d : Nat) (u : List Nat) :=
  count (fun x => if key shift label d x = u then 1 else 0) xs

def votes (xs : List X) (d : Nat) (u : List Nat) (c : Nat) :=
  count (fun x => if key shift label d x = u ∧ label x = c then 1 else 0) xs

def modal (xs : List X) (d : Nat) (p : Guess) : Prop :=
  ∀ u c, votes shift label xs d u c ≤ votes shift label xs d u (p u)

theorem existsMin (f : Guess → Nat) : ∃ p, ∀ q, f p ≤ f q := by
  suffices ∀ n, (∃ p, f p = n) → ∃ p, ∀ q, f p ≤ f q from
    this (f (fun _ => 0)) ⟨_, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨p, hp⟩
    by_cases h : ∀ q, f p ≤ f q
    · exact ⟨p, h⟩
    · have h : ∃ q, f q < f p := by
        apply Classical.byContradiction
        intro no
        exact h (fun q => Nat.le_of_not_gt (fun e => no ⟨q, e⟩))
      obtain ⟨q, hq⟩ := h
      exact ih (f q) (by omega) ⟨q, rfl⟩

theorem update (xs : List X) (d : Nat) (p : Guess) (u : List Nat) (c : Nat) :
    error shift label xs d (fun v => if v = u then c else p v) +
      votes shift label xs d u c =
    error shift label xs d p + votes shift label xs d u (p u) := by
  unfold error votes
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [count]
    by_cases h : key shift label d x = u
    · simp only [wrong, h, if_true, true_and] at *
      split <;> split <;> omega
    · simp only [wrong, h, if_false, false_and] at *
      omega

theorem bestModal (xs : List X) (d : Nat) (p : Guess)
    (h : best shift label xs d p) : modal shift label xs d p := by
  intro u c
  have cmp := h (fun v => if v = u then c else p v)
  have := update shift label xs d p u c
  omega

theorem existsModal (xs : List X) (d : Nat) :
    ∃ p, modal shift label xs d p := by
  obtain ⟨p, hp⟩ := existsMin (error shift label xs d)
  exact ⟨p, bestModal shift label xs d p hp⟩

-- Replace the competitor one observed context at a time.
theorem modalBest (xs : List X) (d : Nat) (p : Guess)
    (h : modal shift label xs d p) : best shift label xs d p := by
  suffices ∀ ys : List X, ∀ q : Guess, ∃ r : Guess,
      error shift label xs d r ≤ error shift label xs d q ∧
      ∀ x ∈ ys, r (key shift label d x) = p (key shift label d x) by
    intro q
    obtain ⟨r, hr, agree⟩ := this xs q
    have e : error shift label xs d p = error shift label xs d r := by
      clear h hr this
      unfold error
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [count, count, ih (fun y hy => agree y (by simp [hy]))]
        simp only [wrong, agree x (by simp)]
    exact e ▸ hr
  intro ys
  induction ys with
  | nil => intro q; exact ⟨q, Nat.le_refl _, by simp⟩
  | cons y ys ih =>
    intro q
    obtain ⟨r, hr, ha⟩ := ih q
    let u := key shift label d y
    refine ⟨fun v => if v = u then p u else r v, ?_, ?_⟩
    · have e := update shift label xs d r u (p u)
      have := h u (r u)
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with same | mem
      · subst x
        simp [u]
      · by_cases eq : key shift label d x = u
        · simp [eq]
        · simp [eq, ha x mem]

theorem refineError (xs : List X) (d : Nat) (p q : Guess)
    (h : modal shift label xs (d+1) q) :
    error shift label xs (d+1) q ≤ error shift label xs d p := by
  have le := modalBest shift label xs (d+1) q h (fun u => p (u.take d))
  have eq : wrong shift label (d+1) (fun u => p (u.take d)) = wrong shift label d p := by
    funext x
    simp only [wrong, takeKey]
  unfold error at *
  rwa [eq] at le

theorem extendMass (xs : List X) (h : (xs.map shift).Perm xs) (d : Nat)
    (c : Nat) (u : List Nat) :
    mass shift label xs (d+1) (c::u) = votes shift label xs d u c := by
  unfold mass votes
  rw [← shiftCount shift (fun x =>
    if key shift label d x = u ∧ label x = c then 1 else 0) xs h]
  simp only [key, List.cons.injEq, and_comm]

theorem half (xs : List X) (d : Nat) (p : Guess) (h : modal shift label xs d p)
    (x : X) (bad : label x ≠ p (key shift label d x)) :
    2 * votes shift label xs d (key shift label d x) (label x) ≤
      mass shift label xs d (key shift label d x) := by
  let u := key shift label d x
  have bound : votes shift label xs d u (label x) + votes shift label xs d u (p u) ≤
      mass shift label xs d u := by
    apply sumPair
    intro y _
    change label x ≠ p u at bad
    split <;> split <;> split <;> simp_all
  have := h u (label x)
  change 2 * votes shift label xs d u (label x) ≤ mass shift label xs d u
  omega

def potential (xs : List X) (d : Nat) :=
  count (fun x => (mass shift label xs d (key shift label d x)).log2) xs

theorem start (xs : List X) : potential shift label xs 0 = xs.length * xs.length.log2 := by
  have init : mass shift label xs 0 [] = xs.length := by
    unfold mass
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [count, key, if_true, List.length_cons] at *; omega
  have same (v : Nat) (ys : List X) : count (fun _ => v) ys = ys.length * v := by
    induction ys with
    | nil => simp [count]
    | cons x ys ih => simp [count, ih, Nat.succ_mul, Nat.add_comm]
  unfold potential
  simp only [key, init, same]

theorem reduceLog (a b : Nat) (p : 0 < b) (le : b ≤ a) : b.log2 ≤ a.log2 := by
  apply Nat.le_of_not_gt
  intro t
  have := (Nat.log2_lt (n := a) (k := b.log2) (by omega)).mp t
  have := Nat.log2_self_le (n := b) (by omega)
  omega

theorem oneStep (xs : List X) (hs : (xs.map shift).Perm xs) (d : Nat)
    (p : Guess) (h : modal shift label xs d p) :
    error shift label xs d p + potential shift label xs (d+1) ≤
      potential shift label xs d := by
  unfold error potential
  rw [← shiftCount shift (wrong shift label d p) xs hs,
      ← shiftCount shift (fun x => (mass shift label xs d (key shift label d x)).log2) xs hs]
  apply sumPair
  intro x hx
  have pos : 0 < mass shift label xs (d+1) (key shift label (d+1) x) :=
    positive _ xs x hx (by simp)
  rw [key, extendMass shift label xs hs] at pos ⊢
  let u := key shift label d (shift x)
  let child := votes shift label xs d u (label (shift x))
  let parent := mass shift label xs d u
  change 0 < child at pos
  change wrong shift label d p (shift x) + child.log2 ≤ parent.log2
  unfold wrong
  split
  · rw [Nat.zero_add]
    apply reduceLog _ _ pos
    have le : child + count (fun _ => 0) xs ≤ parent := by
      apply sumPair
      intro y _
      split <;> split <;> simp_all
    omega
  · rename_i e
    have h2 : 2 * child ≤ parent := half shift label xs d p h (shift x) e
    apply Nat.le_of_not_gt
    intro ht
    have z := (Nat.log2_lt (n := parent) (k := child.log2+1) (by omega)).mp (by omega)
    rw [Nat.pow_succ] at z
    have := Nat.log2_self_le (n := child) (by omega)
    omega

theorem modalBound (xs : List X) (hs : (xs.map shift).Perm xs) (D : Nat)
    (p : Guess) (h : modal shift label xs D p) :
    (D+1) * error shift label xs D p ≤ xs.length * xs.length.log2 := by
  suffices (D+1) * error shift label xs D p + potential shift label xs (D+1) ≤
      xs.length * xs.length.log2 by omega
  induction D generalizing p with
  | zero =>
    have step := oneStep shift label xs hs 0 p h
    rw [start] at step
    simpa using step
  | succ d ih =>
    obtain ⟨q, ok⟩ := existsModal shift label xs d
    have low := ih q ok
    have step := oneStep shift label xs hs (d+1) p h
    have le := Nat.mul_le_mul_left (d+1) (refineError shift label xs d q p h)
    rw [Nat.succ_mul]
    omega

#print axioms existsModal
#print axioms modalBest
#print axioms modalBound
end AuditContext
