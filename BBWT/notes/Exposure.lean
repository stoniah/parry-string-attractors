import BBWT.Inversion

/-! Two singleton rows immediately before the marked factor in inverse BBWT. -/
namespace LinearBBWT.Exposure
set_option autoImplicit false

private theorem fixedEnd {f : Nat → Nat} {i m : Nat} {t : Word}
    (eq : (i :: t).map f = t ++ [m]) (fix : f i = i) : i = m := by
  induction t with
  | nil => simpa [fix] using eq
  | cons x t ih =>
    have e := List.cons.inj eq
    have a := e.1
    rw [fix] at a
    subst x
    exact ih e.2

private theorem absent {f : Nat → Nat} {i m j : Nat} {t : Word}
    (eq : (i :: t).map f = t ++ [m]) (fix : f j = j) (ne : j ≠ m) : j ∉ t := by
  induction t generalizing i with
  | nil => simp
  | cons x t ih =>
    have e : (x :: t).map f = t ++ [m] := (List.cons.inj eq).2
    intro a
    rcases List.mem_cons.mp a with a | a
    · subst x
      exact ne (fixedEnd e fix)
    · exact ih e a

private theorem leastCycle {f : Nat → Nat} {s : Word} {m : Nat}
    (bk : Book f (· < ·) s) (mem : m ∈ s) (lo : ∀ i ∈ s, m ≤ i) :
    ∃ t r, s = t ++ [m] ++ r ∧ Loop f m t ∧ (∀ i ∈ t ++ r, m < i) ∧
      Book f (· < ·) r := by
  cases bk with
  | empty => contradiction
  | @more k t r e low rest =>
    have a := lo k (by simp)
    have h : m = k := by
      by_cases ne : m = k
      · exact ne
      have l := low m (by simp [ne] at mem; simpa using mem)
      omega
    subst k
    exact ⟨_,_,rfl,e,low,rest⟩

private theorem pop {f : Nat → Nat} {s : Word} {m : Nat}
    (bk : Book f (· < ·) s) (mem : m ∈ s) (lo : ∀ i ∈ s, m ≤ i) (fix : f m = m) :
    ∃ r, s = m :: r ∧ (∀ i ∈ r, m < i) ∧ Book f (· < ·) r := by
  obtain ⟨t,r,rfl,e,low,rest⟩ := leastCycle bk mem lo
  cases t with
  | nil => exact ⟨r,rfl,low,rest⟩
  | cons j t =>
    have a : f m = j := (List.cons.inj e).1
    have b := low j (by simp)
    omega

theorem twoFixed {f : Nat → Nat} {s : Word} (bk : Book f (· < ·) s)
    (has : ∀ i, i ≤ 2 → i ∈ s) (a : f 1 = 1) (b : f 2 = 2) :
    ∃ u v, s.reverse = u ++ [2,1,0] ++ v := by
  obtain ⟨t,r,h,e,lo,rest⟩ := leastCycle bk (has 0 (by decide)) (by simp)
  have carry (i : Nat) (i1 : 0 < i) (i2 : i ≤ 2) (fix : f i = i) : i ∈ r := by
    have no := absent e fix (Nat.ne_of_gt i1)
    have m := has i i2
    simpa [h,no,(Nat.ne_of_gt i1)] using m
  have one := carry 1 (by decide) (by decide) a
  have two := carry 2 (by decide) (by decide) b
  obtain ⟨u,hr,lu,bu⟩ := pop rest one (fun i hi => lo i (List.mem_append_right _ hi)) a
  rw [hr] at two
  obtain ⟨v,hu,_,_⟩ := pop bu (m := 2) (by simpa using two) lu b
  exact ⟨v.reverse,t.reverse,by simp [h,hr,hu,List.append_assoc]⟩

/-- 0 is the unique marker, 1 the minimum high symbol. -/
theorem markerBlock (d : Nat) (u : Word) (hd : 1 < d)
    (one : u.countP (fun x => x = 0) = 1) :
    ∃ l r, inverse (d :: 1 :: 1 :: u) = l ++ [1,1,0] ++ r := by
  let L := d :: 1 :: 1 :: u
  have a : lf L 1 = 1 := by
    change lf ([d] ++ 1 :: 1 :: u) [d].length = 1
    rw [lfAt]
    simp [rank,hd,one]
  have b : lf L 2 = 2 := by
    change lf ([d,1] ++ 1 :: u) [d,1].length = 2
    rw [lfAt]
    simp [rank,hd,one]
  obtain ⟨F,s,c,w⟩ := decode L
  have has : ∀ i, i ≤ 2 → i ∈ s := by
    intro i hi
    apply (c.mem _).mpr
    simp [L]; omega
  obtain ⟨x,y,h⟩ := twoFixed c.book has a b
  have xa : F[1]? = some 1 := by simpa [a] using c.labels 1 1 (by rfl)
  have xb : F[2]? = some 1 := by simpa [b] using c.labels 2 1 (by rfl)
  have xp : F[0]? = some 0 := by
    have hz : 0 ∈ u := by
      by_cases miss : 0 ∈ u
      · exact miss
      have zz : u.countP (fun x => x = 0) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        have : x ≠ 0 := fun e => miss (e ▸ hx)
        simp; omega
      omega
    have mem : 0 ∈ F := c.col.mem_iff.mp (by simp [L,hz])
    have sort := c.sorted
    cases F with
    | nil => contradiction
    | cons j F =>
      rcases List.mem_cons.mp mem with e|e
      · simp [e.symm]
      · have : j ≤ 0 := (List.pairwise_cons.mp sort).1 0 e
        simp [Nat.eq_zero_of_le_zero this]
  refine ⟨x.map (value F), y.map (value F), ?_⟩
  rw [← w,h,List.map_append,List.map_append]
  simp [value,xa,xb,xp]

/-- The first LF step determines both trailing letters of the inverse. -/
private theorem endsWith (j : Nat) (u : Word)
    (one : (j :: u).countP (fun n => n = 0) = 1) :
    ∃ r, inverse (1 :: j :: u) = r ++ [j,1] := by
  let L : Word := 1 :: j :: u
  have a : lf L 0 = 1 := by
    change lf ([] ++ 1 :: j :: u) ([] : Word).length = 1
    rw [lfAt]
    simpa [rank] using one
  obtain ⟨F,s,c,w⟩ := decode L
  obtain ⟨t,r,h,cyc,_,_⟩ := leastCycle c.book ((c.mem 0).mpr (by simp [L])) (by simp)
  have read : value F 1 = 1 := by
    simp [value,show F[1]? = some 1 by simpa [a] using c.labels 0 1 rfl]
  have next : value F (lf L 1) = j := by simp [value,c.labels 1 j rfl]
  cases t with
  | nil => simp [Loop,a] at cyc
  | cons k t =>
    have : k = 1 := (List.cons.inj cyc).1.symm.trans a
    subst k
    unfold Loop at cyc
    rw [← w,h,← cyc]
    refine ⟨r.reverse.map (value F) ++ t.reverse.map (value F ∘ lf L),?_⟩
    simp [a,read,next,List.append_assoc]

/-- If the marker wraps and the input to BBWT ends in two minima,
    the projected inverse again ends in those two minima. -/
theorem wrappedPair (w u : Word) (one : w.countP (fun n => n = 0) = 1)
    (wrap : bbwt (w ++ [1,1]) = u ++ [0]) :
    ∃ r, inverse (0 :: u) = r ++ [1,1,0] := by
  have perm := preserves (w ++ [1,1])
  rw [wrap] at perm
  have zero := perm.countP_eq (p := fun n => n = 0)
  simp [List.countP_append,one] at zero
  have len := perm.length_eq
  simp at len
  obtain ⟨v,hv⟩ := firstLetter (w ++ [1]) 1
  simp [wrap] at hv
  match u with
  | [] => simp at len
  | [i] => simp at len; simp [len] at one
  | i :: j :: t =>
    simp at hv
    have hi := hv.1
    subst i
    have count : (j :: (t ++ [0])).countP (fun n => n = 0) = 1 := by
      change ((j :: t) ++ [0]).countP (fun n => n = 0) = 1
      rw [List.countP_append]
      simpa using zero
    obtain ⟨r,e⟩ := endsWith j _ count
    have eq : w ++ [1,1] = r ++ [j,1] := by
      rw [← leftInverse (w ++ [1,1]),wrap]
      exact e
    have eq' : [1,1] = [j,1] := List.append_inj_right eq (by simpa using congrArg List.length eq)
    simp at eq'
    subst j
    simp at zero
    let L : Word := 0 :: 1 :: 1 :: t
    have z : lf L 0 = 0 := by
      change lf ([] ++ 0 :: 1 :: 1 :: t) ([] : Word).length = 0
      rw [lfAt]
      simp [rank]
    have a : lf L 1 = 1 := by
      change lf ([0] ++ 1 :: 1 :: t) [0].length = 1
      rw [lfAt]
      simpa [rank] using zero
    have b : lf L 2 = 2 := by
      change lf ([0,1] ++ 1 :: t) [0,1].length = 2
      rw [lfAt]
      simpa [rank] using zero

    obtain ⟨F,s,c,out⟩ := decode L
    obtain ⟨x,hx,lx,bx⟩ := pop c.book ((c.mem 0).mpr (by simp [L])) (by simp) z
    have m1 := (c.mem 1).mpr (by simp [L])
    have m2 := (c.mem 2).mpr (by simp [L])
    obtain ⟨y,hy,ly,by'⟩ := pop bx (m := 1) (by simpa [hx] using m1) lx a
    obtain ⟨v,hv,_,_⟩ := pop by' (m := 2) (by simpa [hx,hy] using m2) ly b
    have l0 : F[0]? = some 0 := by simpa [z] using c.labels 0 0 rfl
    have l1 : F[1]? = some 1 := by simpa [a] using c.labels 1 1 rfl
    have l2 : F[2]? = some 1 := by simpa [b] using c.labels 2 1 rfl
    refine ⟨v.reverse.map (value F),?_⟩
    rw [← out,hx,hy,hv]
    simp [value,l0,l1,l2]

#print axioms wrappedPair
#print axioms twoFixed
#print axioms markerBlock
end LinearBBWT.Exposure
