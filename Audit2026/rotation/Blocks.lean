import Std

/-! Lexicographic comparison after stripping a repeated block.
A finite threshold can be continued by repeating its end symbol forever.
Only the first q entries of P are used. -/
namespace BlockRank

abbrev Seq := Nat → Nat

def Before (X Y : Seq) : Prop :=
  ∃ i, (∀ h, h < i → X h = Y h) ∧ X i < Y i

def Low (q : Nat) (X P : Seq) : Prop :=
  ∃ i, i < q ∧ (∀ h, h < i → X h = P h) ∧ X i < P i

def Diff (q : Nat) (X P : Seq) : Prop := Low q X P ∨ Low q P X

def push (q : Nat) (P X : Seq) : Seq :=
  fun i => if i < q then P i else X (i-q)

def copies (q : Nat) (P X : Seq) : Nat → Seq
  | 0 => X
  | k+1 => push q P (copies q P X k)

variable {q a b : Nat} {P X Y : Seq}

theorem asymm (h : Before X Y) : ¬ Before Y X := by
  obtain ⟨i, hi, lt⟩ := h
  rintro ⟨j, hj, gt⟩
  rcases Nat.lt_trichotomy i j with l | rfl | l
  · have := hj i l
    omega
  · omega
  · have := hi j l
    omega

theorem cancel : Before (push q P X) (push q P Y) ↔ Before X Y := by
  constructor
  · rintro ⟨i, hi, lt⟩
    have le : q ≤ i := by
      by_cases h : i < q
      · simp [push, h] at lt
      · omega
    refine ⟨i-q, ?_, by simpa [push, Nat.not_lt.mpr le] using lt⟩
    intro h hl
    simpa [push, show ¬ h+q < q by omega] using hi (h+q) (by omega)
  · rintro ⟨i, hi, lt⟩
    refine ⟨i+q, ?_, by simpa [push, show ¬ i+q < q by omega] using lt⟩
    intro h hl
    by_cases small : h < q
    · simp [push, small]
    · simpa [push, small] using hi (h-q) (by omega)

theorem lowFirst (h : Low q X P) : Before X (push q P Y) := by
  obtain ⟨i, le, hi, lt⟩ := h
  refine ⟨i, ?_, by simpa [push, le] using lt⟩
  intro j hj
  simpa [push, show j < q by omega] using hi j hj

theorem highFirst (h : Low q P X) : Before (push q P Y) X := by
  obtain ⟨i, le, hi, lt⟩ := h
  refine ⟨i, ?_, by simpa [push, le] using lt⟩
  intro j hj
  simpa [push, show j < q by omega] using hi j hj

theorem strip (hx : Diff q X P) (hy : Diff q Y P) :
    Before (copies q P X a) (copies q P Y b) ↔
      (a < b ∧ Low q X P) ∨ (b < a ∧ Low q P Y) ∨ (a = b ∧ Before X Y) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [copies]
    | succ k =>
      simp only [copies, Nat.zero_lt_succ, true_and, Nat.not_lt_zero,
        false_and, Nat.zero_ne_add_one, or_false]
      rcases hx with l | h
      · exact iff_of_true (lowFirst l) l
      · exact iff_of_false (asymm (highFirst h)) (fun l =>
          asymm (highFirst (Y := X) h) (lowFirst l))
  | succ k ih =>
    cases b with
    | zero =>
      simp only [copies, Nat.zero_lt_succ, true_and, Nat.not_lt_zero,
        false_and, Nat.succ_ne_zero, or_false, false_or]
      rcases hy with l | h
      · exact iff_of_false (asymm (lowFirst l)) (fun h =>
          asymm (lowFirst (Y := Y) l) (highFirst h))
      · exact iff_of_true (highFirst h) h
    | succ j =>
      simpa only [copies, cancel, Nat.succ_lt_succ_iff, Nat.succ.injEq] using
        (ih (b := j))

theorem compose (j : Nat) :
    copies q P (copies q P Y b) j = copies q P Y (b+j) := by
  induction j with
  | zero => rfl
  | succ k ih => rw [copies, ih, ← Nat.add_assoc, copies]

theorem compareAP (hx : Diff q X P) (hy : Diff q Y P) (j : Nat) :
    Before (copies q P X a) (copies q P (copies q P Y b) j) ↔
      (a < b+j ∧ Low q X P) ∨ (b+j < a ∧ Low q P Y) ∨
      (a = b+j ∧ Before X Y) := by
  rw [compose, strip hx hy]

theorem monotoneLow (hx : Low q X P) (hy : Low q Y P)
    (h : ¬ Before (copies q P Y b) (copies q P X a)) : a ≤ b := by
  exact Nat.le_of_not_gt (fun l =>
    h ((strip (.inl hy) (.inl hx)).mpr (.inl ⟨l, hy⟩)))

theorem antitoneHigh (hx : Low q P X) (hy : Low q P Y)
    (h : ¬ Before (copies q P Y b) (copies q P X a)) : b ≤ a := by
  exact Nat.le_of_not_gt (fun l =>
    h ((strip (.inr hy) (.inr hx)).mpr (.inr (.inl ⟨l, hx⟩))))

/-- The factor consists of the first n letters of f. If the q letters before
c = n-u continue periodically through the first q letters after the wrap,
the first and last q letters of the factor coincide. -/
theorem wrap {f : Seq} {n u : Nat} (hq : 0 < q) (short : q < n)
    (room : q + u ≤ n)
    (unbordered : ∀ l, 0 < l → l < n →
        ¬ (∀ i, i < l → f i = f (n-l+i))) :
    ¬ (∀ i, i < u+q →
        f ((n-u-q+i) % n) = f ((n-u-q+i+q) % n)) := by
  intro matchBlock
  apply unbordered q hq short
  intro i hi
  have eq := matchBlock (u+i) (by omega)
  rw [show n-u-q+(u+i) = n-q+i by omega,
      show n-q+i+q = i+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i < n by omega),
      Nat.mod_eq_of_lt (show n-q+i < n by omega)] at eq
  exact eq.symm

#print axioms wrap
#print axioms compareAP
#print axioms monotoneLow
#print axioms antitoneHigh
end BlockRank
