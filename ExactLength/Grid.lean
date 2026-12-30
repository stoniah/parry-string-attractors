import ExactLength.Product

/-! Binary concatenation grid with an arbitrary list of marked suffixes.
A row stores the encoding of a suffix without its final three zeroes.
The left staircase and right blocks are actual lists of bits. -/
namespace JointGrid

open List LocalContexts
set_option autoImplicit false

abbrev Bits := List Bool

def C : Bits := [true, false, false]
def tailCode (v : Bits) : Bits := v ++ [false, false, false]

def power : Nat → Bits
  | 0 => []
  | j+1 => power j ++ C

def stairs (z : Bits) : Nat → Bits
  | 0 => []
  | p+1 => stairs z p ++ z ++ power (p+1)

def part (g : Bits → Bits) (p : Nat) (v : Bits) :=
  [true, false] ++ tailCode v ++ power p ++ [true] ++ g v

def word (v : Bits) (j : Nat) := [false] ++ tailCode v ++ power (j+2)

def answers (vs : List Bits) (p : Nat) :=
  vs.flatMap (fun v => (range (p-1)).map (word v))

theorem rigidity (v w : Bits) (j k : Nat)
    (h : tailCode v ++ power j = tailCode w ++ power k) :
    v = w ∧ j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp [tailCode, power] at h; exact ⟨h, rfl⟩
    | succ k =>
      have bad : tailCode v = (tailCode w ++ power k) ++ C := by
        simpa [power, append_assoc] using h
      have r := congrArg List.reverse bad
      simp [tailCode, C] at r
  | succ j ih =>
    cases k with
    | zero =>
      have bad : tailCode w = (tailCode v ++ power j) ++ C := by
        simpa [power, append_assoc] using h.symm
      have r := congrArg List.reverse bad
      simp [tailCode, C] at r
    | succ k =>
      have h' : (tailCode v ++ power j) ++ C = (tailCode w ++ power k) ++ C := by
        simpa [power, append_assoc] using h
      obtain ⟨a, b⟩ := ih k (append_cancel_right h')
      exact ⟨a, congrArg Nat.succ b⟩

theorem distinct {v w : Bits} {j k : Nat} (h : word v j = word w k) :
    v = w ∧ j = k := by
  have t : tailCode v ++ power (j+2) = tailCode w ++ power (k+2) := by
    simpa [word] using h
  obtain ⟨a, b⟩ := rigidity v w _ _ t
  exact ⟨a, by omega⟩

theorem count (vs : List Bits) (p : Nat) :
    (answers vs p).length = vs.length * (p-1) := by
  induction vs with
  | nil => simp [answers]
  | cons v vs ih =>
    unfold answers at *
    simp [ih, Nat.add_mul, Nat.add_comm]

theorem unique (vs : List Bits) (p : Nat) (h : vs.Nodup) :
    (answers vs p).Nodup := by
  apply pairwise_flatMap.mpr
  constructor
  · intro v _
    exact Pairwise.map (word v) (fun _ _ ne eq => ne (distinct eq).2) nodup_range
  · apply Pairwise.imp _ h
    intro v w ne x hx y hy eq
    obtain ⟨j, _, rfl⟩ := mem_map.mp hx
    obtain ⟨k, _, rfl⟩ := mem_map.mp hy
    exact ne (distinct eq).1

theorem two_blocks (z : Bits) (j p : Nat) (h : j+2 ≤ p) :
    z ++ power (j+1) ++ z <:+: stairs z p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h' : j+2 ≤ p
    · exact (ih h').trans (IsPrefix.isInfix ⟨z ++ power (p+1), by simp [stairs, append_assoc]⟩)
    · have hp : p = j+1 := by omega
      subst p
      exact ⟨stairs z j, power (j+2), by simp [stairs, append_assoc]⟩

theorem leftover (j p : Nat) (h : j ≤ p) : ∃ t, power p = power j ++ t := by
  induction p with
  | zero =>
    have : j = 0 := by omega
    exact ⟨[], by simp [this]⟩
  | succ p ih =>
    by_cases e : j ≤ p
    · obtain ⟨t, ht⟩ := ih e
      exact ⟨t ++ C, by rw [power, ht, append_assoc]⟩
    · have hj : j = p+1 := by omega
      exact ⟨[], by simp [hj]⟩

theorem nextOne (j p : Nat) (h : j ≤ p) :
    ∃ t, power p ++ [true] = power j ++ [true] ++ t := by
  by_cases e : j = p
  · exact ⟨[], by simp [e]⟩
  obtain ⟨t, ht⟩ := leftover (j+1) p (by omega)
  exact ⟨[false, false] ++ t ++ [true], by simp [ht, power, C, append_assoc]⟩

/-- The gap allows arbitrary bits between the two witnesses.
In the intended join these include the terminal 1 of the first word and
the first block of the second, before the first short separator. -/
theorem grid (p : Nat) (z gap : Bits) (vs : List Bits) (g : Bits → Bits)
    (hz : ∃ w, z = [true, false, false, false] ++ w)
    (rows : ∀ v ∈ vs, ∃ t, z = t ++ [false, false] ++ tailCode v)
    (x : Bits) (hx : x ∈ answers vs p) :
    center (stairs z p ++ gap ++ vs.flatMap (part g p)) x := by
  obtain ⟨v, hv, hw⟩ := mem_flatMap.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
  have h : j+2 ≤ p := by have := mem_range.mp hj; omega
  have l : false :: (word v j ++ [false]) <:+: stairs z p := by
    obtain ⟨pre, hs⟩ := rows v hv
    obtain ⟨post, he⟩ := hz
    refine IsInfix.trans ?_ (two_blocks z j p h)
    refine ⟨pre, post, ?_⟩
    calc
      _ = (pre ++ [false, false] ++ tailCode v) ++ power (j+1) ++
          ([true, false, false, false] ++ post) := by
            simp [word, power, C, append_assoc]
      _ = _ := by rw [← hs, ← he]
  have r : true :: (word v j ++ [true]) <:+: vs.flatMap (part g p) := by
    obtain ⟨u, w, hw⟩ := mem_iff_append.mp hv
    have mid : part g p v <:+: vs.flatMap (part g p) := by
      rw [hw, flatMap_append, flatMap_cons, ← append_assoc]
      exact infix_append _ _ _
    obtain ⟨t, ht⟩ := nextOne (j+2) p h
    refine IsInfix.trans ?_ mid
    refine ⟨[], t ++ g v, ?_⟩
    unfold part
    rw [append_assoc _ (power p) [true], ht]
    simp [word, append_assoc]
  have ll : stairs z p <:+: stairs z p ++ gap ++ vs.flatMap (part g p) :=
    ⟨[], gap ++ vs.flatMap (part g p), by simp [append_assoc]⟩
  have rr : vs.flatMap (part g p) <:+: stairs z p ++ gap ++ vs.flatMap (part g p) :=
    ⟨stairs z p ++ gap, [], by simp⟩
  exact ⟨some false, some false, some true, some true, full.mpr (l.trans ll),
    full.mpr (r.trans rr), by decide, by decide⟩

#print axioms count
#print axioms unique
#print axioms grid

end JointGrid

namespace JointProduct
open List LocalContexts
set_option autoImplicit false

variable {α : Type} {s t x y : List α}

/-- A right-unextendible residual word cannot use a start-class slot
already paying for a longer forest root x ++ [b]. -/
theorem incompatible {b : α} (hy : y <:+: s)
    (hs : x ++ [b] <:+: s) (ht : x ++ [b] <:+: t)
    (same : sameEnds s.reverse y.reverse x.reverse)
    (longest : y.length ≤ x.length)
    (resid : noLeft s.reverse t.reverse y.reverse) : False := by
  have pf : y <+: x := by
    rcases suffixChain hy.reverse same with h | h
    · simpa using h.reverse
    · have h' : x <+: y := by simpa using h.reverse
      obtain ⟨z, rfl⟩ := h'
      simp only [length_append] at longest
      have ez : z = [] := length_eq_zero_iff.mp (by omega)
      simp [ez]
  have pre : y <+: x ++ [b] := pf.trans ⟨[b], rfl⟩
  have eq := noLeftSuffix hs.reverse ht.reverse resid pre.reverse
  have len := congrArg List.length eq
  simp at len
  omega

/-- A fixed common left witness cannot charge all outgoing letters in
one document. Even a terminal continuation exempts one edge. -/
theorem spare {a : α} (ha : a :: x <:+: s) :
    ∃ r, cell s x (some a) r ∧
      ∀ b : α, (¬ (a :: (x ++ [b]) <:+: s)) → r ≠ some b := by
  obtain ⟨r, hr⟩ := row.mpr ha
  exact ⟨r, hr, fun _ miss e => miss (full.mp (e ▸ hr))⟩

#print axioms incompatible
#print axioms spare
end JointProduct
