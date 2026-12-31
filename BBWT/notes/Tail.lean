import BBWT.Inversion

/-! Rotating a marked column. The marker has rank 0 and b has rank 1. -/
namespace LinearBBWT.Tail
set_option autoImplicit false

private theorem fall (x y : Nat) (s : Word) (hx : 1 < x) (hy : y ≠ 1)
    (one : (y :: s).countP (fun n => n = 0) = 1)
    (i : Nat) (hi : 2 ≤ i) (e : (1 :: 1 :: x :: y :: s)[i]? = some 1) :
    lf (1 :: 1 :: x :: y :: s) i < i := by
  match i with
  | 0 | 1 => omega
  | 2 => simp at e; omega
  | 3 => simp at e; omega
  | j+4 =>
    change s[j]? = some 1 at e
    obtain ⟨u,v,rfl,rfl⟩ := decompose e
    change lf ((1 :: 1 :: x :: y :: u) ++ 1 :: v) (1 :: 1 :: x :: y :: u).length < _
    rw [lfAt, rank]
    have eq : v.countP (fun c => c < 1) = v.countP (fun c => c = 0) := by
      exact congrArg (fun p => v.countP p) (by funext c; simp)
    rw [eq]
    by_cases q : y = 0
    · simp [q,List.countP_append] at one
      simp [q,hx]
      rw [List.countP_eq_zero.mpr (by simpa using one.2)]
      omega
    · have h : 1 < y := by omega
      simp [q,List.countP_append] at one
      simp [hx,h]
      omega

private theorem zeroFirst {F : Word} (sz : Ordered F) (m : 0 ∈ F) : value F 0 = 0 := by
  cases F with
  | nil => contradiction
  | cons a t =>
    rcases List.mem_cons.mp m with e|e
    · simp [value,e.symm]
    · have h := (List.pairwise_cons.mp sz).1 0 e
      simp [value, Nat.eq_zero_of_le_zero h]

private theorem splitBook {f : Nat → Nat} {s : Word}
    (c : Book f (· < ·) s) (h : 0 ∈ s) (a : f 0 = 1) (b : f 1 = 2) :
    ∃ t r, s = (1 :: 2 :: t) ++ [0] ++ r ∧ Book f (· < ·) r ∧ (∀ j ∈ r, 0 < j) := by
  cases c with
  | empty => contradiction
  | @more m t r cyc low bk =>
    have eq : m = 0 := by
      by_cases h0 : 0 = m
      · exact h0.symm
      have := low 0 (by simp [h0] at h; simpa using h)
      omega
    subst m
    cases t with
    | nil => simp [Loop,a] at cyc
    | cons j u =>
      have : j = 1 := (List.cons.inj cyc).1.symm.trans a
      subst j
      cases u with
      | nil => simp [Loop,a,b] at cyc
      | cons k t =>
        have : k = 2 := (List.cons.inj (List.cons.inj cyc).2).1.symm.trans b
        subst k
        exact ⟨t,r,rfl,bk,fun j h => low j (List.mem_append_right _ h)⟩

private theorem toZero {L : Word} (unique : L.countP (fun n => n = 0) = 1)
    {m : Nat} (e : L[m]? = some 0) : lf L m = 0 := by
  obtain ⟨l,r,rfl,rfl⟩ := decompose e
  rw [lfAt,rank]
  have h : l.countP (fun i => 0 < i) = l.length := by
    simp [List.countP_append] at unique
    apply List.countP_eq_length.mpr
    intro i hi
    have q := List.countP_eq_zero.mp (show l.countP (fun a => a = 0) = 0 by omega) i hi
    simp at q ⊢
    omega
  simp [h]

/-- After removal of the marker and moving its suffix to the front, the last
    symbol is above b, or the word ends in bb. -/
theorem endDichotomy (x y : Nat) (s : Word) (hx : 1 < x) (hy : y ≠ 1)
    (one : (y :: s).countP (fun n => n = 0) = 1) :
    (∃ w, inverse (1 :: 1 :: x :: y :: s) = 0 :: (w ++ [1,1])) ∨
    (∃ u v d, 1 < d ∧ inverse (1 :: 1 :: x :: y :: s) = u ++ d :: 0 :: v) := by
  let L := 1 :: 1 :: x :: y :: s
  have xnz : x ≠ 0 := by omega
  have unique : L.countP (fun n => n = 0) = 1 := by simpa [L,xnz] using one
  have zm : 0 ∈ L := by
    by_cases h : 0 ∈ L
    · exact h
    · have z : L.countP (fun n => n = 0) = 0 := by
        apply List.countP_eq_zero.mpr
        intro j hj
        have : j ≠ 0 := fun e => h (e ▸ hj)
        simp [this]
      omega
  have a : lf L 0 = 1 := by
    change lf ([] ++ 1 :: 1 :: x :: y :: s) ([] : Word).length = 1
    rw [lfAt]
    simpa [rank,xnz] using one
  have b : lf L 1 = 2 := by
    change lf ([1] ++ 1 :: x :: y :: s) [1].length = 2
    rw [lfAt]
    simp [rank,xnz] at *
    omega
  obtain ⟨F,z,c,w⟩ := decode L
  have first := zeroFirst c.sorted (c.col.mem_iff.mp zm)
  have h1 : value F 1 = 1 := by simp [value, show F[1]? = some 1 by simpa [a] using c.labels 0 1 rfl]
  have h2 : value F 2 = 1 := by simp [value, show F[2]? = some 1 by simpa [b] using c.labels 1 1 rfl]
  obtain ⟨t,r,eq,bk,lo⟩ := splitBook c.book ((c.mem 0).mpr (by simp [L])) a b
  rw [← w,eq]
  cases bk with
  | empty =>
    left
    exact ⟨t.reverse.map (value F),by simp [first,h1,h2]⟩
  | @more m u v cyc low _ =>
    right
    have mp := lo m (by simp)
    have mi := (c.mem m).mp (by simp [eq])
    let d := L[m]
    have lab : L[m]? = some d := List.getElem?_eq_getElem mi
    have prev : value F (lf L m) = d := by simp [value,c.labels _ _ lab]
    have up : m ≤ lf L m := by
      cases u with
      | nil => exact Nat.le_of_eq (List.cons.inj cyc).1.symm
      | cons k u => rw [(List.cons.inj cyc).1]; exact Nat.le_of_lt (low k (by simp))
    have high : 1 < d := by
      have nz : d ≠ 0 := by
        intro hd
        have := toZero unique (lab.trans (congrArg some hd))
        omega
      have two : 2 ≤ m := by
        by_cases q : m = 1
        · have nd := c.indices.nodup_iff.mpr List.nodup_range
          simp [eq,q] at nd
        · omega
      have ne : d ≠ 1 := by
        intro h
        have := fall x y s hx hy one m two (lab.trans (congrArg some h))
        change lf L m < m at this
        omega
      omega
    refine ⟨v.reverse.map (value F) ++ u.reverse.map (value F ∘ lf L), t.reverse.map (value F) ++ [1,1],
      d, high, ?_⟩
    unfold Loop at cyc
    rw [← cyc]
    simp [prev,h1,h2,first,List.append_assoc]

#print axioms endDichotomy
end LinearBBWT.Tail
