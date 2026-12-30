import BBWT

/-! A multi-letter growth step in the concrete two-way BBWT graph.
    Rows are numbered from zero. -/
namespace LinearBBWT
set_option autoImplicit false

private theorem splitCount (v : Word) (x j : Nat) (hj : j < v.count x) :
    ∃ l r, v = l ++ x :: r ∧ l.count x = j := by
  induction v generalizing j with
  | nil => simp at hj
  | cons c v ih =>
    by_cases h : c = x
    · subst c
      simp [List.count_cons] at hj
      cases j with
      | zero => exact ⟨[], v, rfl, rfl⟩
      | succ j =>
        obtain ⟨l,r,hv,hl⟩ := ih j (by omega)
        exact ⟨x :: l, r, by simp [hv], by simp [List.count_cons,hl]⟩
    · simp [List.count_cons,h] at hj
      obtain ⟨l,r,hv,hl⟩ := ih j hj
      exact ⟨c :: l, r, by simp [hv], by simp [List.count_cons,h,hl]⟩

private theorem smallCount (v : Word) (x : Nat) (low : ∀ c ∈ v, c ≤ x) :
    v.countP (fun c => c < x) + v.count x = v.length := by
  induction v with
  | nil => simp
  | cons c v ih =>
    have le := low c (by simp)
    specialize ih (fun y hy => low y (by simp [hy]))
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst c
      simp [List.countP_cons,List.count_cons]
      omega
    · simp [List.countP_cons,List.count_cons,lt, Nat.ne_of_lt lt]
      omega

/-- At every remaining x rank, the inverse LF step goes left by at most m. -/
theorem rankJump {v s : Word} {x a m i : Nat}
    (low : ∀ c ∈ v, c ≤ x) (high : ∀ c ∈ s, x ≤ c) (ax : a < x)
    (size : m + v.count x = v.length + 1) (lo : m ≤ i) (hi : i ≤ v.length) :
    ∃ l r, v ++ s ++ [a] = l ++ x :: r ∧ rank l x r = i ∧
      l.length < i ∧ i ≤ l.length + m := by
  obtain ⟨l,r,e,cnt⟩ := splitCount v x (i-m) (by omega)
  subst v
  have sm := smallCount r x (fun y hy => low y (by simp [hy]))
  have z : l.countP (fun c => x < c) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y hy
    simp [low y (by simp [hy])]
  have t : s.countP (fun c => c < x) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y hy
    simp [high y hy]
  refine ⟨l,r ++ s ++ [a],by simp,?_⟩
  have cl := List.count_le_length (a := x) (l := l)
  simp [List.count_append,List.count_cons] at size
  simp [rank,List.countP_append,z,t,ax]
  omega

private theorem chain {L F y v s : Word} {pos : Nat → Nat} {a x m j : Nat}
    (rows : Rows L F y pos) (eL : L = v ++ s ++ [a])
    (low : ∀ c ∈ v, c ≤ x) (high : ∀ c ∈ s, x ≤ c) (ax : a < x)
    (size : m + v.count x = v.length + 1) (start : F[j]? = some a)
    (d i : Nat) (hi : i ≤ v.length) (room : m + d*m ≤ i) (back : Back L i j) :
    ∃ t, y.drop (pos i) = List.replicate (d+1) x ++ t := by
  induction d generalizing i with
  | zero =>
    obtain ⟨l,r,e,rk,_⟩ := rankJump low high ax size (i := i) (by omega) hi
    have xi := rows.matchLetter l x r (eL.trans e)
    rw [rk] at xi
    have atY := rows.read i x xi
    obtain ⟨bound,val⟩ := List.getElem?_eq_some_iff.mp atY
    exact ⟨_, by rw [List.drop_eq_getElem_cons bound,val]; rfl⟩
  | succ d ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨l,r,e,rk,lt,bound⟩ := rankJump low high ax size (i := i) (by omega) hi
    have xi := rows.matchLetter l x r (eL.trans e)
    rw [rk] at xi
    have b : Back L l.length j := .step (eL.trans e) (by rw [rk]; exact back)
    have xl : F[l.length]? = some x := by
      obtain ⟨l',r',e',rk',_⟩ := rankJump low high ax size (i := l.length)
        (by omega) (by omega)
      rw [← rk']
      exact rows.matchLetter l' x r' (eL.trans e')
    have step := rows.adjacent l x r j x a (eL.trans e) b xl start ax
    rw [rk] at step
    obtain ⟨t,tail⟩ := ih l.length (by omega) (by omega) b
    obtain ⟨atY,val⟩ := List.getElem?_eq_some_iff.mp (rows.read i x xi)
    exact ⟨t, by rw [List.drop_eq_getElem_cons atY,val, ← step,tail,
                       List.replicate_succ]; rfl⟩

/-- d+1 copies can be installed in one inverse/forward pair. The largest
    permitted d is (v.count x - 1) / m. The permutation and sortedness
    hypotheses specify exactly the remaining target and the installed suffix. -/
theorem growMany (a x m d : Nat) (v f s : Word)
    (perm : (a :: v).Perm (f ++ List.replicate (d+1) x))
    (ord : Ordered (f ++ (List.replicate (d+1) x ++ s))) (ax : a < x)
    (size : m + v.count x = v.length + 1) (room : d*m < v.count x) :
    ∃ v', (a :: v').Perm f ∧ Path bbwt inverse (a :: (v ++ s))
      (a :: (v' ++ (List.replicate (d+1) x ++ s))) 2 := by
  let t := List.replicate (d+1) x ++ s
  let F := f ++ t
  let L := v ++ s ++ [a]
  obtain ⟨_,os,between⟩ := List.pairwise_append.mp ord
  have high : Ordered (x :: s) := by
    rw [List.replicate_succ'] at os
    exact (List.pairwise_append.mp (by rw [List.append_assoc] at os; exact os :
        Ordered (List.replicate d x ++ ([x] ++ s)))).2.1
  have low : ∀ c ∈ v, c ≤ x := by
    intro c hc
    have mem := perm.mem_iff.mp (List.mem_cons_of_mem a hc)
    rcases List.mem_append.mp mem with e|e
    · exact between c e x (by simp)
    · exact Nat.le_of_eq (List.mem_replicate.mp e).2
  have lf : L.Perm F := by
    have mid : (a :: (v ++ s)).Perm F := by simpa [F,t] using perm.append_right s
    exact (List.perm_append_comm (l₁ := v ++ s) (l₂ := [a])).trans mid
  obtain ⟨pos,rows⟩ := allRows L F ord lf
  have len : v.length = (f ++ List.replicate d x).length := by
    have e := perm.length_eq
    simp at e ⊢
    omega
  have ef : F = (f ++ List.replicate d x) ++ x :: s := by
    simp [F,t,List.replicate_succ']
  obtain ⟨⟨j,b,hj⟩,l,r,ey,el⟩ :=
    descendingBlock rows s v _ x a rfl ef len low high ax
  obtain ⟨r',tail⟩ := chain rows (v := v) (s := s) rfl low
    (List.pairwise_cons.mp high).1 ax size hj d v.length (by omega) (by omega) b
  rw [← el,ey,List.drop_left] at tail
  rw [tail] at ey
  let U := (r' ++ l) ++ [a]
  have cut : Path bbwt inverse (inverse L) (t.reverse ++ U) 0 := by
    rw [ey]
    simpa [t,U] using Path.rot (B := bbwt) (I := inverse)
      (l ++ [a]) (s.reverse ++ List.replicate (d+1) x ++ r')
  have p : Path bbwt inverse (a :: (v ++ s)) (t.reverse ++ U) 1 :=
    ((Path.rot [a] (v ++ s)).join (Path.inv L)).join cut
  have uf : U.Perm f := by
    have e : (U ++ t).Perm F :=
      List.perm_append_comm.trans
        (((List.reverse_perm t).symm.append_right U).trans ((p.perm bbwtFacts).symm.trans
          (by simpa [F,t] using perm.append_right s)))
    exact (List.perm_append_right_iff t).mp e
  have bd : ∀ c ∈ U, ∀ e ∈ t, c ≤ e := fun c hc => between c (uf.mem_iff.mp hc)
  obtain ⟨v',eq⟩ := firstLetter (r' ++ l) a
  refine ⟨v',?_,?_⟩
  · rw [← eq]; exact (preserves U).trans uf
  · have step := p.join (Path.fwd _)
    rw [highBlock bbwtFacts t U os bd, show bbwt U = a :: v' from eq] at step
    exact step

#print axioms rankJump
#print axioms growMany

/-- Compute the number of rounds by reading the largest uninstalled symbol first.
    The initial fuel is the length of the target. -/
def rounds (a : Nat) : Nat → Word → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, x::v =>
    if x = a then 0 else
      1 + rounds a k (v.drop (v.count x / (v.length - v.count x)))

private theorem frontCopies {x d : Nat} {v : Word}
    (ord : v.Pairwise (fun i j => j ≤ i)) (bound : ∀ i ∈ v, i ≤ x)
    (room : d ≤ v.count x) :
    v = List.replicate d x ++ v.drop d := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    cases v with
    | nil => simp at room
    | cons y ys =>
      obtain ⟨le,s⟩ := List.pairwise_cons.mp ord
      have eq : y = x := by
        apply Classical.byContradiction
        intro ne
        have no : ys.count x = 0 := List.count_eq_zero.mpr (by
          intro h
          exact ne (Nat.le_antisymm (bound _ (by simp)) (le x h)))
        simp [List.count_cons,no,ne] at room
      subst y
      simp [List.count_cons] at room
      have e := ih s (fun i hi => bound i (by simp [hi])) room
      simpa [List.replicate_succ] using congrArg (List.cons x) e

private theorem finishMany (a fuel : Nat) (rev v s : Word)
    (perm : (a :: v).Perm rev.reverse) (ord : Ordered (rev.reverse ++ s))
    (small : ∀ c ∈ rev, a ≤ c) (enough : rev.length ≤ fuel) :
    Path bbwt inverse (a :: (v ++ s)) (rev.reverse ++ s) (2 * rounds a fuel rev) := by
  induction fuel generalizing rev v s with
  | zero =>
    have := perm.length_eq
    simp at this
    omega
  | succ fuel ih =>
    cases rev with
    | nil => have := perm.length_eq; simp at this
    | cons x rev =>
      have dec := List.pairwise_reverse.mp (List.pairwise_append.mp ord).1
      obtain ⟨hi,dec'⟩ := List.pairwise_cons.mp dec
      have ax := small x (by simp)
      by_cases eq : x = a
      · subst x
        have all : ∀ c ∈ (a :: rev).reverse, c = a := by
          intro c hc
          have h := List.mem_reverse.mp hc
          exact Nat.le_antisymm (by rcases List.mem_cons.mp h with h|h
                                    · exact Nat.le_of_eq h
                                    · exact hi _ h) (small c h)
        have g : a :: v = (a :: rev).reverse := by
          have rpt := List.eq_replicate_of_mem all
          rw [rpt] at perm ⊢
          exact List.perm_replicate.mp perm
        simpa [rounds] using (show Path bbwt inverse ((a :: v) ++ s)
          ((a :: rev).reverse ++ s) 0 from by rw [g]; exact .nil _)
      · let m := rev.length - rev.count x
        let d := rev.count x / m
        have dm : d*m ≤ rev.count x := Nat.div_mul_le_self _ _
        have dd : d ≤ rev.count x := Nat.div_le_self _ _
        have split : (x :: rev).reverse =
            (rev.drop d).reverse ++ List.replicate (d+1) x := by
          have e := congrArg List.reverse (frontCopies dec' hi dd)
          rw [List.reverse_append,List.reverse_replicate] at e
          rw [List.reverse_cons,e,List.append_assoc,List.replicate_succ']
        have eqCount := perm.count_eq x
        have eqLen := perm.length_eq
        simp [List.count_cons,Ne.symm eq] at eqCount
        simp at eqLen enough
        have size : m + v.count x = v.length + 1 := by
          have less := List.count_le_length (a := x) (l := rev)
          unfold m
          omega
        have room : d*m < v.count x := by omega
        rw [split] at perm ord ⊢
        rw [List.append_assoc] at ord ⊢
        obtain ⟨v',rest,step⟩ := growMany a x m d v (rev.drop d).reverse s perm ord
          (by omega) size room
        have next := ih _ v' _ rest ord (fun c hc => small c
          (by exact List.mem_cons_of_mem _ ((List.drop_sublist d rev).subset hc)))
          (by rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le _ _) enough)
        have h := step.join next
        simp only [rounds,if_neg eq]
        rw [Nat.mul_add,Nat.mul_one]
        exact h

theorem jumpSorting (w F : Word) (a : Nat) (an : w.Perm F)
    (sorted : Ordered F) (mem : a ∈ w) (small : ∀ c ∈ w, a ≤ c) :
    Path bbwt inverse w F (2 * rounds a F.length F.reverse) := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp mem
  subst w
  have rot : Path bbwt inverse (l ++ a :: r) (a :: (r ++ l)) 0 := .rot _ _
  have p := (rot.perm bbwtFacts).symm.trans an
  have t := finishMany a F.length F.reverse (r ++ l) [] (by simpa using p)
    (by simpa using sorted) (by
      intro c hc
      exact small c (an.mem_iff.mpr (List.mem_reverse.mp hc))) (by simp)
  simpa using rot.join (by simpa using t : Path bbwt inverse (a :: (r ++ l))
    F (2 * rounds a F.length F.reverse))

theorem jumpDiameter (w y F : Word) (a : Nat) (an : w.Perm y) (target : w.Perm F)
    (sorted : Ordered F) (mem : a ∈ w) (small : ∀ c ∈ w, a ≤ c) :
    Path bbwt inverse w y (4 * rounds a F.length F.reverse) := by
  have left := jumpSorting w F a target sorted mem small
  have right := jumpSorting y F a (an.symm.trans target) sorted (an.mem_iff.mp mem)
    (fun c hc => small c (an.mem_iff.mpr hc))
  have p := left.join (right.symm bbwtFacts)
  rw [show 4 * rounds a F.length F.reverse =
    2 * rounds a F.length F.reverse + 2 * rounds a F.length F.reverse by omega]
  exact p

#print axioms jumpSorting
#print axioms jumpDiameter
end LinearBBWT
