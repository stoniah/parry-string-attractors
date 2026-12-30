import BBWT.Rotations
/-! Numbering the sorted rows and identifying the LF permutation. -/
namespace LinearBBWT
set_option autoImplicit false

def value (s : Word) (i : Nat) := (s[i]?).getD 0
def lf (s : Word) (i : Nat) := rank (s.take i) (value s i) (s.drop (i+1))

theorem atHead {α : Type} (u : List α) (d : α) (v : List α) :
    (u ++ d :: v)[u.length]? = some d := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem lfAt (u : Word) (d : Nat) (v : Word) :
    lf (u ++ d :: v) u.length = rank u d v := by
  unfold lf value
  rw [List.take_left,atHead]
  have e : (u ++ d :: v).drop (u.length+1) = v := by
    rw [← List.drop_drop,List.drop_left]; rfl
  rw [e]; rfl

theorem Iter.ofBack {s : Word} {i j : Nat} (h : Back s i j) : Iter (lf s) i j := by
  induction h with
  | refl => exact .refl _
  | step e _ h => apply Iter.next; rw [e,lfAt]; rwa [e] at h

theorem decompose {α : Type} {s : List α} {i : Nat} {x : α} (e : s[i]? = some x) :
    ∃ u v, s = u ++ x :: v ∧ u.length = i := by
  obtain ⟨hl,hd⟩ := List.getElem?_eq_some_iff.mp e
  refine ⟨s.take i,s.drop (i+1),?_,by simp [Nat.min_eq_left (Nat.le_of_lt hl)]⟩
  have t := List.take_append_drop i s
  rw [List.drop_eq_getElem_cons hl,hd] at t
  exact t.symm

/-- Last and first columns plus the list of cycle indices in reverse text order. -/
structure Code (L F s : Word) : Prop where
  col : L.Perm F
  sorted : Ordered F
  indices : s.Perm (List.range L.length)
  book : Book (lf L) (· < ·) s
  labels : ∀ i c, L[i]? = some c → F[lf L i]? = some c

theorem Code.unique {L F G s t : Word} (h : Code L F s) (k : Code L G t) :
    F = G ∧ s = t :=
  ⟨List.Perm.eq_of_sorted (fun _ _ _ _ a b => Nat.le_antisymm a b) h.sorted k.sorted
      (h.col.symm.trans k.col), h.book.unique k.book (h.indices.trans k.indices.symm)⟩

noncomputable section
open Classical
def number (xs : List Key) (x : Key) := xs.countP (fun y => decide (earlier y x))

theorem asym {x y : Key} (a : earlier x y) : ¬ earlier y x :=
  fun b => early_irrefl _ (early_trans a b)

theorem sides {u v : List Key} {x : Key} (ord : (u ++ x :: v).Pairwise earlier) :
    (∀ y ∈ u, earlier y x) ∧ (∀ y ∈ v, earlier x y) :=
  ⟨fun y h => (List.pairwise_append.mp ord).2.2 _ h x (by simp),
    (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1⟩

theorem numAt {u v : List Key} {x : Key} (ord : (u ++ x :: v).Pairwise earlier) :
    number (u ++ x :: v) x = u.length := by
  obtain ⟨a,b⟩ := sides ord
  unfold number
  rw [List.countP_append,List.countP_eq_length.mpr (fun y hy => decide_eq_true (a y hy))]
  have z : (x :: v).countP (fun y => decide (earlier y x)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y hy
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp hy with rfl|e
    · exact early_irrefl _
    · exact asym (b y e)
  rw [z,Nat.add_zero]

variable {xs : List Key}
theorem numIndex (ord : xs.Pairwise earlier) (i : Nat) (hi : i < xs.length) :
    number xs xs[i] = i := by
  generalize e : xs[i] = x
  obtain ⟨u,v,k,l⟩ := decompose ((List.getElem?_eq_getElem hi).trans (congrArg some e))
  rw [k,numAt (by rwa [← k]),l]

theorem numRead (ord : xs.Pairwise earlier) {x : Key} (hx : x ∈ xs) :
    xs[number xs x]? = some x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [numIndex ord i hi]; exact List.getElem?_eq_getElem hi

theorem numInc (ord : xs.Pairwise earlier) (x : Key) (hx : x ∈ xs) (y : Key)
    (hy : y ∈ xs) (l : earlier x y) : number xs x < number xs y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  rw [numIndex ord i hi,numIndex ord j hj]
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact a
  · subst j; exact False.elim (early_irrefl _ l)
  · exact False.elim (asym l (List.pairwise_iff_getElem.mp ord j i hj hi a))

theorem numAll (ord : xs.Pairwise earlier) :
    xs.map (number xs) = List.range xs.length := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map,List.getElem_range]; exact numIndex ord i _

theorem countSplit (u : List Key) (d : Nat) :
    u.countP (fun x => x.last ≤ d) + u.countP (fun x => d < x.last) = u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    split <;> split <;> simp_all <;> omega

/-- Moving the last letter to the front of a row has stable rank lf. -/
theorem rankPrev (ord : xs.Pairwise earlier) (perm : (xs.map Key.prev).Perm xs)
    (x : Key) (hx : x ∈ xs) :
    number xs x.prev = lf (xs.map Key.last) (number xs x) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨a,b⟩ := sides ord
  rw [numAt ord,List.map_append,List.map_cons]
  have atx : lf (u.map Key.last ++ x.last :: v.map Key.last) u.length =
      rank (u.map Key.last) x.last (v.map Key.last) := by
    simpa using lfAt (u.map Key.last) x.last (v.map Key.last)
  rw [atx]
  let p := fun y => decide (earlier (Key.prev y) x.prev)
  have left : u.countP p = u.countP (fun i => i.last ≤ x.last) := by
    apply List.countP_congr
    intro y hy
    simp [p,prev_order,a y hy]; omega
  have right : v.countP p = v.countP (fun i => i.last < x.last) := by
    apply List.countP_congr
    intro y hy
    simp [p,prev_order,asym (b y hy)]
  unfold number
  rw [← perm.countP_eq,List.countP_map]
  change (u ++ x :: v).countP p = _
  rw [List.countP_append,List.countP_cons_of_neg (by simp [p,early_irrefl]),left,right]
  unfold rank
  rw [List.length_map,List.countP_map,List.countP_map]
  have s := countSplit u x.last
  simp only [Function.comp_def]
  omega


theorem certify {ys : List Key} (album : Book Key.prev earlier ys)
    (ord : xs.Pairwise earlier) (p : xs.Perm ys) :
    Code (xs.map Key.last) (xs.map Key.start) (ys.map (number xs)) ∧
    (ys.map (number xs)).reverse.map (value (xs.map Key.start)) = ys.reverse.map Key.start ∧
    (xs.map Key.last).Perm (ys.reverse.map Key.start) := by
  have move := (p.map Key.prev).trans (album.perm.trans p.symm)
  have both : (xs.map Key.last).Perm (xs.map Key.start) := by
    have e := move.map Key.start
    rw [List.map_map] at e
    exact e
  have read : ∀ x ∈ xs, (xs.map Key.start)[number xs x]? = some x.start :=
    fun x hx => by rw [List.getElem?_map,numRead ord hx]; rfl
  refine ⟨⟨both,?_,?_,?_,?_⟩,?_,both.trans ((p.trans (List.reverse_perm _).symm).map _)⟩
  · rw [Ordered,List.pairwise_map]
    exact ord.imp early_start
  · rw [List.length_map,← numAll ord]; exact p.symm.map _
  · exact album.transfer _ (fun i hi => rankPrev ord move i (p.mem_iff.mpr hi))
      (fun i hi j hj => numInc ord i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj))
  · intro i c e
    rw [List.getElem?_map] at e
    cases t : xs[i]? with
    | none => simp [t] at e
    | some x =>
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp t
      rw [t] at e
      change some xs[i].last = some c at e
      have eq := Option.some.inj e
      subst c
      have hx := List.getElem_mem hi
      have step := rankPrev ord move _ hx
      rw [numIndex ord i hi] at step
      rw [← step]
      exact read _ (move.mem_iff.mp (List.mem_map_of_mem hx))
  · rw [← List.map_reverse,List.map_map]
    apply List.map_congr_left
    intro x h
    have hx := p.mem_iff.mpr (List.mem_reverse.mp h)
    simp [value,read _ hx]

def Decodes (L w : Word) : Prop :=
  ∃ F s, Code L F s ∧ s.reverse.map (value F) = w

theorem decoded_unique {L w v : Word} (h : Decodes L w) (k : Decodes L v) : w = v := by
  obtain ⟨F,s,a,rfl⟩ := h
  obtain ⟨G,t,b,rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := a.unique b
  rfl

theorem encode (w : Word) : Decodes (bbwt w) w ∧ (bbwt w).Perm w := by
  obtain ⟨album,distinct,read⟩ := matrix_ok w
  obtain ⟨p,ord⟩ := orderTable _ distinct
  obtain ⟨code,dec,perm⟩ := certify album ord p
  exact ⟨⟨_,_,code,dec.trans read⟩,by rwa [read] at perm⟩

theorem injective {w v : Word} (h : bbwt w = bbwt v) : w = v :=
  decoded_unique (encode w).1 (by rw [h]; exact (encode v).1)

end
end LinearBBWT
