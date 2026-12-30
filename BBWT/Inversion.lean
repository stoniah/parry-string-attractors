import BBWT.Column
/-! Unconditional inversion and the complete instance of the abstract proof. -/
namespace LinearBBWT
set_option autoImplicit false
noncomputable section

theorem preserves (w : Word) : (bbwt w).Perm w := (encode w).2

def inverse (L : Word) : Word := (onto injective preserves L).choose
theorem rightInverse (L : Word) : bbwt (inverse L) = L := (onto injective preserves L).choose_spec
theorem leftInverse (w : Word) : inverse (bbwt w) = w := injective (rightInverse _)

theorem decode (L : Word) : Decodes L (inverse L) := by
  have p := (encode (inverse L)).1
  rwa [rightInverse] at p

theorem encode_of_decode {L w : Word} (h : Decodes L w) : bbwt w = L := by
  rw [decoded_unique h (decode L),rightInverse]

theorem Code.mem {L F s : Word} (c : Code L F s) (i : Nat) :
    i ∈ s ↔ i < L.length := c.indices.mem_iff.trans List.mem_range

theorem Code.first {L F s : Word} (c : Code L F s) (a : Nat) (e : L[0]? = some a) :
    ∃ r, s.reverse.map (value F) = r ++ [a] := by
  have mem := (c.mem 0).mpr (List.getElem?_eq_some_iff.mp e).choose
  have read : value F (lf L 0) = a := by simp [value,c.labels _ _ e]
  have code := c.book
  cases code with
  | empty => contradiction
  | @more m t r loop low _ =>
    have eq : m = 0 := by
      by_cases h : 0 = m
      · exact h.symm
      have := low 0 (by simp [h] at mem; simpa using mem)
      omega
    subst m
    unfold Loop at loop
    rw [← loop,List.map_cons,List.cons_append,List.reverse_cons,List.map_append]
    rw [List.map_singleton,read]
    exact ⟨_,rfl⟩

theorem firstLetter (u : Word) (a : Nat) : ∃ v, bbwt (u ++ [a]) = a :: v := by
  obtain ⟨F,s,c,w⟩ := (encode (u ++ [a])).1
  generalize eq : bbwt (u ++ [a]) = L at *
  cases L with
  | nil => have hp := (preserves (u ++ [a])).length_eq; rw [eq] at hp; simp at hp
  | cons d v =>
    obtain ⟨r,h⟩ := c.first d rfl
    rw [w] at h
    have e : [a] = [d] := List.append_inj_right h (by simpa using congrArg List.length h)
    simp at e
    exact ⟨v,by rw [e]⟩

theorem lfHigh {L : Word} {d : Nat} (high : ∀ c ∈ L, c ≤ d) :
    lf (L ++ [d]) L.length = L.length := by
  rw [lfAt,rank]
  have z : L.countP (fun c => d < c) = 0 :=
    List.countP_eq_zero.mpr (by intro x h; simp [high x h])
  simp [z]

theorem lfSame {L : Word} {d : Nat} (high : ∀ c ∈ L, c ≤ d) (i : Nat) (hi : i < L.length) :
    lf (L ++ [d]) i = lf L i := by
  obtain ⟨u,v,e,l⟩ := decompose (List.getElem?_eq_getElem hi)
  generalize he : L[i] = x at e
  have le := high x (by rw [← he]; exact List.getElem_mem hi)
  rw [e,← l,List.append_assoc,List.cons_append,lfAt,lfAt]
  simp [rank,List.countP_append,Nat.not_lt_of_le le]

theorem Book.extend {f : Nat → Nat} {s : Word} (b : Book f (· < ·) s) (n : Nat)
    (hi : ∀ i ∈ s, i < n) (fixed : f n = n) : Book f (· < ·) (s ++ [n]) := by
  induction b with
  | empty =>
    exact Book.more (f := f) (lt := (· < ·)) (t := []) (r := []) (m := n)
      (by simp [Loop,fixed]) (by simp) .empty
  | @more m t r loop low _ ih =>
    rw [List.append_assoc (t ++ [m])]
    refine .more loop ?_ (ih (fun i h => hi i (List.mem_append_right _ h)))
    intro i h
    rw [← List.append_assoc] at h
    rcases List.mem_append.mp h with e|e
    · exact low i e
    · rw [List.mem_singleton.mp e]; exact hi m (by simp)

theorem Code.extend {L F s : Word} (c : Code L F s) (d : Nat) (h : ∀ a ∈ L, a ≤ d) :
    Code (L ++ [d]) (F ++ [d]) (s ++ [L.length]) := by
  have l := c.col.length_eq
  have same := lfSame h
  have fix := lfHigh h
  refine ⟨c.col.append_right _,?_,?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨c.sorted,by simp,?_⟩
    intro x hx a ha
    rw [List.mem_singleton.mp ha]
    exact h _ (c.col.mem_iff.mpr hx)
  · simpa [List.range_succ] using c.indices.append_right [L.length]
  · have old : Book (lf (L ++ [d])) (· < ·) s := by
      simpa using c.book.transfer (g := lf (L ++ [d])) (rel := (· < ·)) id
        (fun i hi => (same i ((c.mem i).mp hi)).symm) (fun _ _ _ _ e => e)
    exact old.extend _ (fun i hi => (c.mem i).mp hi) fix
  · intro i x e
    by_cases p : i < L.length
    · rw [List.getElem?_append_left p] at e
      have lab := c.labels i x e
      rw [same _ p,List.getElem?_append_left (List.getElem?_eq_some_iff.mp lab).choose,lab]
    have b := (List.getElem?_eq_some_iff.mp e).choose
    simp at b
    have z : i = L.length := by omega
    subst i
    rw [fix]
    rw [atHead] at e
    rw [l,atHead]; exact e

theorem highLetter (u : Word) (d : Nat) (hi : ∀ a ∈ u, a ≤ d) :
    bbwt (d :: u) = bbwt u ++ [d] := by
  obtain ⟨F,s,c,w⟩ := (encode u).1
  have h := c.extend d (fun a ha => hi a ((preserves u).mem_iff.mp ha))
  apply encode_of_decode
  refine ⟨_,_,h,?_⟩
  have e : value (F ++ [d]) (bbwt u).length = d := by
    rw [c.col.length_eq,value,atHead]; rfl
  rw [List.reverse_append,show [(bbwt u).length].reverse = [(bbwt u).length] by rfl,List.singleton_append,List.map_cons,e,← w]
  apply congrArg (List.cons d)
  apply List.map_congr_left
  intro i hi
  have l := (c.mem i).mp (List.mem_reverse.mp hi)
  rw [c.col.length_eq] at l
  simp [value,List.getElem?_append_left l]

private theorem posAt {x : Nat} {u v : Word} (nd : (u ++ x :: v).Nodup) :
    (u ++ x :: v).idxOf x = u.length := by
  have nm : x ∉ u := fun h =>
    (List.pairwise_append.mp nd).2.2 _ h x (by simp) rfl
  simp [List.idxOf_append,nm]

theorem Code.rows {L F s : Word} (c : Code L F s) :
    Rows L F (s.reverse.map (value F)) (fun i => s.reverse.idxOf i) := by
  have nd : s.reverse.Nodup :=
    ((List.reverse_perm _).trans c.indices).nodup_iff.mpr List.nodup_range
  constructor
  · intro i d e
    have le := (List.getElem?_eq_some_iff.mp e).choose
    rw [← c.col.length_eq] at le
    have mem : i ∈ s.reverse := List.mem_reverse.mpr ((c.mem i).mpr le)
    obtain ⟨l,r,h⟩ := List.mem_iff_append.mp mem
    rw [h] at nd ⊢
    rw [posAt nd,List.getElem?_map,atHead]
    simp [value,e]
  · intro u d v h
    have e := c.labels u.length d (by rw [h]; exact atHead _ _ _)
    rw [h,lfAt] at e; exact e
  · intro u d v j x b e back atX atB bx
    have lt : j < u.length := by
      obtain ⟨i,hi⟩ := List.getElem?_eq_some_iff.mp atX
      obtain ⟨k,hk⟩ := List.getElem?_eq_some_iff.mp atB
      rcases Nat.lt_trichotomy j u.length with a|a|a
      · exact a
      · subst j; omega
      · have := List.pairwise_iff_getElem.mp c.sorted _ _ i k a
        omega
    obtain ⟨l,r,h⟩ := c.book.adj (Iter.ofBack back)
      ((c.mem _).mpr (by rw [e]; simp)) lt
    rw [e,lfAt] at h
    rw [h] at nd ⊢
    rw [posAt nd]
    have nd' : ((l ++ [rank u d v]) ++ u.length :: r).Nodup := by simpa using nd
    simpa using posAt nd'

theorem allRows (L F : Word) (sorted : Ordered F) (perm : L.Perm F) :
    ∃ pos, Rows L F (inverse L) pos := by
  obtain ⟨G,s,c,h⟩ := decode L
  have eq := List.Perm.eq_of_sorted (fun _ _ _ _ a b => Nat.le_antisymm a b) sorted c.sorted
    (perm.symm.trans c.col)
  rw [eq,← h]
  exact ⟨_,c.rows⟩

theorem bbwtFacts : Facts bbwt inverse :=
  ⟨preserves,rightInverse,leftInverse,highLetter,firstLetter,allRows⟩

/-- No BBWT assumptions. Letters are ranks in any finite ordered alphabet. -/
theorem linearDiameter (w y : Word) (a : Nat) (an : w.Perm y)
    (mem : a ∈ w) (small : ∀ c ∈ w, a ≤ c) :
    ∃ n, n ≤ 4 * (w.length - w.count a) ∧ Path bbwt inverse w y n :=
  diameter bbwtFacts w y a an mem small

theorem forwardIff (w y : Word) : Forward bbwt w y ↔ w.Perm y :=
  reachability bbwtFacts w y

end
end LinearBBWT
