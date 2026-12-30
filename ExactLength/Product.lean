import ExactLength.Contexts

/-! Local ingredients of the product bound and the binary lower bound.
    A continuation is the entire text after the occurrence. -/
namespace JointProduct
open List LocalContexts
variable {α : Type} {s t x y : List α}

def cont (s x q : List α) : Prop := ∃ p, p ++ x ++ q = s

def sameEnds (s x y : List α) : Prop := ∀ q, cont s x q ↔ cont s y q

theorem suffixChain (hx : x <:+: s) (h : sameEnds s x y) :
    x <:+ y ∨ y <:+ x := by
  obtain ⟨p, q, eq⟩ := hx
  obtain ⟨r, hr⟩ := (h q).mp ⟨p, eq⟩
  have he : r ++ y = p ++ x := append_cancel_right (hr.trans eq.symm)
  exact suffix_or_suffix_of_suffix (l₃ := p ++ x) ⟨p, rfl⟩ ⟨r, he⟩

theorem prefixRigid (hx : x <:+: s) (h : sameEnds s x y) (pref : x <+: y) : x = y := by
  obtain ⟨w, rfl⟩ := pref
  suffices w = [] by simp [this]
  obtain ⟨p, q, eq⟩ := hx
  have step : ∀ n : Nat, ∀ a b : List α, a.length < n → a ++ x ++ b = s → w = [] := by
    intro n
    induction n with
    | zero => intro a b hn; omega
    | succ n ih =>
      intro a b hn ha
      obtain ⟨u, hu⟩ := (h b).mp ⟨a, ha⟩
      have len := congrArg List.length (hu.trans ha.symm)
      simp only [length_append] at len
      by_cases hw : w.length = 0
      · exact length_eq_zero_iff.mp hw
      · exact ih u (w ++ b) (by omega) (by simpa [append_assoc] using hu)
  exact step (p.length+1) p q (by omega) eq

theorem crossing (hs : x <:+: s) (ht : x <:+: t)
    (a : sameEnds s x y) (b : sameEnds t.reverse x.reverse y.reverse) : x = y := by
  rcases suffixChain ht.reverse b with h | h
  · exact prefixRigid hs a (by simpa using h.reverse)
  · obtain ⟨p, q, eq⟩ := hs
    obtain ⟨r, hr⟩ := (a q).mp ⟨p, eq⟩
    exact (prefixRigid (s := s) (x := y) ⟨r, q, hr⟩ (fun u => (a u).symm)
      (by simpa using h.reverse)).symm

def noLeft (s t x : List α) : Prop :=
  ∀ c, ¬ (c :: x <:+: s ∧ c :: x <:+: t)

theorem noLeftSuffix (hs : y <:+: s) (ht : y <:+: t) (h : noLeft s t x)
    (sub : x <:+ y) : x = y := by
  obtain ⟨p, rfl⟩ := sub
  have hp : ∃ q : List α, p = q.reverse := ⟨p.reverse, by simp⟩
  obtain ⟨q, rfl⟩ := hp
  cases q with
  | nil => simp
  | cons c p =>
    rw [reverse_cons] at hs ht ⊢
    have inc : c :: x <:+: p.reverse ++ [c] ++ x := ⟨p.reverse, [], by simp⟩
    exact (h c ⟨inc.trans hs, inc.trans ht⟩).elim

theorem noLeftUnique (hs : x <:+: s) (ht : x <:+: t) (ys : y <:+: s) (yt : y <:+: t)
    (h : sameEnds s x y) (hx : noLeft s t x) (hy : noLeft s t y) : x = y := by
  rcases suffixChain hs h with u | u
  · exact noLeftSuffix ys yt hx u
  · exact (noLeftSuffix hs ht hy u).symm

theorem rootCharge {a b : α} (as' : a :: x <:+: s) (at' : a :: x <:+: t)
    (sb : x ++ [b] <:+: s) (tb : x ++ [b] <:+: t) (h : noLeft s t (x ++ [b])) :
    center s x ∨ center t x := by
  by_cases f : a :: (x ++ [b]) <:+: s
  · exact .inr (localCenter (a := a) (b := b) ⟨at', tb, fun g => h a ⟨f, g⟩⟩)
  · exact .inl (localCenter (a := a) (b := b) ⟨as', sb, f⟩)

def block (i j : Nat) := replicate i false ++ replicate j true

def stair (m : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => stair m n ++ block m (n+1)

def dual (w : List Bool) := w.reverse.map Bool.not

theorem inside {m j n : Nat} (hj : 0 < j) (hn : j < n) :
    block (m+1) j ++ [false] <:+: stair (m+1) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stair]
    by_cases h : j = n
    · subst n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      rw [stair]
      refine ⟨stair (m+1) k, replicate m false ++ replicate (k+2) true, ?_⟩
      simp [block, replicate_succ, append_assoc]
    · exact (ih (by omega)).trans (IsPrefix.isInfix ⟨_, rfl⟩)

theorem zeros {m i j : Nat} (hi : i < m) (hj : 0 < j) (hj' : j < m) :
    false :: (block i j ++ [false]) <:+: stair m m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ m by omega)
  rw [Nat.add_right_comm i 1 k] at *
  apply IsInfix.trans _ (inside (m := i+k) hj hj')
  clear hi hj'
  induction k with
  | zero => exact ⟨[], [], by simp [block, replicate_succ]⟩
  | succ k ih =>
    change _ <:+: block (i+k+1+1) j ++ [false]
    have eq : block (i+k+1+1) j ++ [false] = false :: (block (i+k+1) j ++ [false]) := by
      simp [block, replicate_succ]
    rw [eq]
    exact infix_cons ih

theorem grid {m i j : Nat} (hi : 0 < i) (hi' : i < m) (hj : 0 < j) (hj' : j < m)
    (sep : List Bool) :
    center (stair m m ++ sep ++ dual (stair m m)) (block i j) := by
  have zz := zeros hi' hj hj'
  have oo : true :: (block i j ++ [true]) <:+: dual (stair m m) := by
    have tmp := (zeros hj' hi hi').reverse.map Bool.not
    simpa [dual, block, append_assoc] using tmp
  have left : stair m m <:+: stair m m ++ sep ++ dual (stair m m) :=
    ⟨[], sep ++ dual (stair m m), by simp⟩
  have right : dual (stair m m) <:+: stair m m ++ sep ++ dual (stair m m) :=
    ⟨stair m m ++ sep, [], by simp⟩
  exact ⟨some false, some false, some true, some true, full.mpr (zz.trans left),
    full.mpr (oo.trans right), by decide, by decide⟩

theorem distinct {i j u v : Nat} (eq : block i j = block u v) : i = u ∧ j = v := by
  constructor
  · simpa [block, count_replicate] using congrArg (count false) eq
  · simpa [block, count_replicate] using congrArg (count true) eq

end JointProduct
