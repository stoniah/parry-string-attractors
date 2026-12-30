import Std

/-! A linear bound on two-way BBWT distance, from standard BBWT
    properties. The complete interface is Facts below. No library beyond Std.
    Words are lists of natural letter ranks. All row numbers start at zero. -/
namespace LinearBBWT
set_option autoImplicit false
abbrev Word := List Nat
abbrev Ordered (s : Word) := s.Pairwise (· ≤ ·)

/-- Stable rank of the letter between u and v. Start with its old position,
    add smaller letters to the right, and subtract larger ones to the left. -/
def rank (u : Word) (d : Nat) (v : Word) :=
  u.length + v.countP (fun c => c < d) - u.countP (fun c => d < c)

/-- A sequence of LF edges, i.e. traversal backwards within a factor. -/
inductive Back (L : Word) : Nat → Nat → Prop
  | refl (i : Nat) : Back L i i
  | step {u v : Word} {d j : Nat} (e : L = u ++ d :: v)
      (rest : Back L (rank u d v) j) : Back L u.length j

/-- pos L i is where row i is read in the cycle decoding of L.
  If a smaller letter is in that cycle, row i cannot start it. Consequently
  its predecessor is immediately to its left in the linear decoding. -/
structure Rows (L F decoded : Word) (pos : Nat → Nat) : Prop where
  read : ∀ i c, F[i]? = some c → decoded[pos i]? = some c
  matchLetter : ∀ u d v, L = u ++ d :: v → F[rank u d v]? = some d
  adjacent : ∀ u d v j c b, L = u ++ d :: v → Back L u.length j →
    F[u.length]? = some c → F[j]? = some b → b < c →
    pos u.length = pos (rank u d v) + 1

/-- Assumed background facts only. The BBWT inversion theorem is
    proved in the companion modules. high and first are the singleton maximum
    and row-zero rules for BBWT. -/
structure Facts (B I : Word → Word) : Prop where
  perm : ∀ u, (B u).Perm u
  undo : ∀ u, B (I u) = u
  redo : ∀ u, I (B u) = u
  high : ∀ (u : Word) (c : Nat), (∀ x ∈ u, x ≤ c) → B (c :: u) = B u ++ [c]
  first : ∀ (u : Word) (a : Nat), ∃ v, B (u ++ [a]) = a :: v
  rows : ∀ L F, Ordered F → L.Perm F → ∃ pos, Rows L F (I L) pos

private theorem atSplit (u : Word) (d : Nat) (v : Word) :
    (u ++ d :: v)[u.length]? = some d := by
  rw [List.getElem?_append_right (by omega)]
  simp

private theorem splitAtLetter {w : Word} {i d : Nat} (h : w[i]? = some d) :
    ∃ l r, w = l ++ d :: r ∧ l.length = i := by
  obtain ⟨hl,hd⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨w.take i, w.drop (i+1), ?_, by simp [Nat.min_eq_left (Nat.le_of_lt hl)]⟩
  have t := List.take_append_drop i w
  rw [List.drop_eq_getElem_cons hl, hd] at t
  exact t.symm

private theorem forcedRank {v s : Word} {a d : Nat}
    (left : ∀ c ∈ v, c ≤ d) (right : ∀ c ∈ s, d ≤ c) (small : a < d) :
    rank v d (s ++ [a]) = v.length + 1 := by
  have z : v.countP (fun c => d < c) = 0 :=
    List.countP_eq_zero.mpr (by intro x hx; simp [left x hx])
  have t : s.countP (fun c => c < d) = 0 :=
    List.countP_eq_zero.mpr (by intro x hx; simp [right x hx])
  simp [rank,List.countP_append,z,t,small]

/-- The suffix forces an unbroken block of the inverse. The extra conclusions
    identify the row of x and certify a smaller letter in its cycle. -/
theorem descendingBlock {L F y : Word} {pos : Nat → Nat} (rows : Rows L F y pos)
    (s v f : Word) (x a : Nat) (eL : L = v ++ s ++ [a]) (eF : F = f ++ x :: s)
    (len : v.length = f.length)
    (lo : ∀ c ∈ v, c ≤ x) (hi : Ordered (x :: s)) (ax : a < x) :
    (∃ j, Back L v.length j ∧ F[j]? = some a) ∧
    ∃ l r, y = (l ++ [a] ++ s.reverse) ++ x :: r ∧
      (l ++ [a] ++ s.reverse).length = pos v.length := by
  induction s generalizing v f x with
  | nil =>
    simp only [List.append_nil] at eL
    have link := rows.matchLetter _ _ _ eL
    have atX : F[v.length]? = some x :=
      by rw [eF,len]; exact atSplit _ _ _
    have path := Back.step eL (Back.refl _)
    refine ⟨⟨_,path,link⟩, ?_⟩
    have next := rows.adjacent _ _ _ _ _ _ eL path atX link ax
    obtain ⟨l,r,ey,el⟩ := splitAtLetter (rows.read _ _ link)
    have hx := rows.read _ _ atX
    rw [ey,next,← el,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hx
    cases r with
    | nil => simp at hx
    | cons c r =>
      simp at hx
      subst c
      exact ⟨l,r,by simpa using ey, by simp [el,next]⟩
  | cons d s ih =>
    obtain ⟨hx,ord⟩ := List.pairwise_cons.mp hi
    have xd := hx d (by simp)
    have ad : a < d := by omega
    have hvs : ∀ c ∈ v ++ [d], c ≤ d := by
      intro c hc
      simp only [List.mem_append,List.mem_singleton] at hc
      rcases hc with h|h
      · exact Nat.le_trans (lo c h) xd
      · omega
    obtain ⟨⟨j,tail,hj⟩,l,r,ey,el⟩ :=
      ih (v ++ [d]) (f ++ [x]) d (by simpa using eL) (by simpa using eF)
        (by simp [len]) hvs ord ad
    have e : L = v ++ d :: (s ++ [a]) := by simpa using eL
    have rk : rank v d (s ++ [a]) = v.length + 1 :=
      forcedRank (fun c hc => Nat.le_trans (lo c hc) xd) (List.pairwise_cons.mp ord).1 ad
    have path : Back L v.length j := Back.step e (by rw [rk]; simpa using tail)
    have atX : F[v.length]? = some x := by
      rw [eF,len]; exact atSplit _ _ _
    have next := rows.adjacent _ _ _ _ _ _ e path atX hj ax
    rw [rk] at next
    rw [show (v ++ [d]).length = v.length + 1 by simp] at el
    have hx' := rows.read _ _ atX
    rw [ey,next,← el,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hx'
    cases r with
    | nil => simp at hx'
    | cons c r =>
      simp at hx'
      subst c
      exact ⟨⟨j,path,hj⟩,l,r,by simpa using ey, by rw [next, ← el]; simp; omega⟩

variable {B I : Word → Word}

/-- The cost counts either transform once. A rotation exchanges any two parts. -/
inductive Path (B I : Word → Word) : Word → Word → Nat → Prop
  | nil (u) : Path B I u u 0
  | rot (u v) : Path B I (u ++ v) (v ++ u) 0
  | fwd (u) : Path B I u (B u) 1
  | inv (u) : Path B I u (I u) 1
  | join {u v w m n} (p : Path B I u v m) (q : Path B I v w n) :
      Path B I u w (m+n)

theorem Path.symm (h : Facts B I) {u v n} (p : Path B I u v n) :
    Path B I v u n := by
  induction p with
  | nil => exact .nil _
  | rot => exact .rot _ _
  | fwd u => simpa [h.redo] using Path.inv (B := B) (I := I) (B u)
  | inv u => simpa [h.undo] using Path.fwd (B := B) (I := I) (I u)
  | join _ _ a b => rw [Nat.add_comm]; exact b.join a

theorem Path.perm (h : Facts B I) {u v n} (p : Path B I u v n) : u.Perm v := by
  induction p with
  | nil => exact .refl _
  | rot => exact List.perm_append_comm
  | fwd u => exact (h.perm u).symm
  | inv u => simpa [h.undo] using h.perm (I u)
  | join _ _ a b => exact a.trans b

theorem highBlock (h : Facts B I) (s u : Word) (ord : Ordered s)
    (bounds : ∀ c ∈ u, ∀ d ∈ s, c ≤ d) :
    B (s.reverse ++ u) = B u ++ s := by
  induction s generalizing u with
  | nil => simp
  | cons x s ih =>
    obtain ⟨le,os⟩ := List.pairwise_cons.mp ord
    have low : ∀ c ∈ u, c ≤ x := fun c hc => bounds c hc x (by simp)
    have more : ∀ c ∈ x :: u, ∀ d ∈ s, c ≤ d := by
      intro c hc d hd
      rcases List.mem_cons.mp hc with e|e
      · exact e ▸ le d hd
      · exact bounds c e d (by simp [hd])
    simp [ih (x :: u) os more,h.high u x low]

/-- Rotate to put a at the end, invert, cut inside a factor,
    then transform forward. No operation on a proper substring is used. -/
theorem grow (h : Facts B I) (a x : Nat) (v f s : Word)
    (perm : (a :: v).Perm (f ++ [x]))
    (ord : Ordered (f ++ x :: s)) (ax : a < x) :
    ∃ v', (a :: v').Perm f ∧ Path B I (a :: (v ++ s)) (a :: (v' ++ x :: s)) 2 := by
  obtain ⟨_,os,between⟩ := List.pairwise_append.mp ord
  have low : ∀ c ∈ v, c ≤ x := by
    intro c hc
    have he := perm.mem_iff.mp (List.mem_cons_of_mem a hc)
    simp only [List.mem_append,List.mem_singleton] at he
    rcases he with e|e
    · exact between c e x (by simp)
    · omega
  have len : v.length = f.length := by
    have e := perm.length_eq
    simp at e
    omega
  let L := v ++ s ++ [a]
  let F := f ++ x :: s
  have lf : L.Perm F := by
    have mid : (a :: (v ++ s)).Perm F := by simpa [F] using perm.append_right s
    exact (List.perm_append_comm (l₁ := v ++ s) (l₂ := [a])).trans mid
  obtain ⟨pos,rows⟩ := h.rows L F ord lf
  obtain ⟨_,l,r,ey,_⟩ := descendingBlock rows s v f x a rfl rfl len low os ax
  let t := x :: s
  let U := (r ++ l) ++ [a]
  have cut : Path B I (I L) (t.reverse ++ U) 0 := by
    rw [ey]
    simpa [t,U] using Path.rot (B := B) (I := I) (l ++ [a]) (s.reverse ++ x :: r)
  have p : Path B I (a :: (v ++ s)) (t.reverse ++ U) 1 :=
    ((Path.rot [a] (v ++ s)).join (Path.inv L)).join cut
  have uf : U.Perm f := by
    have e : (U ++ t).Perm F :=
      List.perm_append_comm.trans
        (((List.reverse_perm t).symm.append_right U).trans ((p.perm h).symm.trans
          (by simpa [F] using perm.append_right s)))
    exact (List.perm_append_right_iff t).mp e
  have bd : ∀ c ∈ U, ∀ d ∈ t, c ≤ d := fun c hc => between c (uf.mem_iff.mp hc)
  obtain ⟨v',eq⟩ := h.first (r ++ l) a
  refine ⟨v',?_,?_⟩
  · rw [← eq]; exact (h.perm U).trans uf
  · have step := p.join (Path.fwd _)
    rw [highBlock h t U os bd, show B U = a :: v' from eq] at step
    exact step

/-- Process the outstanding part of the sorted target in reverse order. -/
theorem finish (h : Facts B I) (a : Nat) (rev v s : Word)
    (perm : (a :: v).Perm rev.reverse)
    (ord : Ordered (rev.reverse ++ s)) (small : ∀ c ∈ rev, a ≤ c) :
    ∃ n, n ≤ 2 * (rev.length - rev.count a) ∧
      Path B I (a :: (v ++ s)) (rev.reverse ++ s) n := by
  induction rev generalizing v s with
  | nil => have := perm.length_eq; simp at this
  | cons x rev ih =>
    rw [List.reverse_cons] at perm ord ⊢
    rw [List.append_assoc,List.singleton_append] at ord ⊢
    have ax := small x (by simp)
    by_cases same : x = a
    · subst x
      have low := (List.pairwise_append.mp ord).2.2
      have all : ∀ c ∈ rev.reverse ++ [a], c = a := by
        intro c hc
        rcases List.mem_append.mp hc with hm|hm
        · exact Nat.le_antisymm (low c hm a (by simp)) (small c (by simpa using Or.inr hm))
        · simpa using hm
      have eq := List.eq_replicate_of_mem all
      have e : a :: v = rev.reverse ++ [a] := by
        rw [eq] at perm ⊢
        exact List.perm_replicate.mp perm
      refine ⟨0,Nat.zero_le _,?_⟩
      have p := Path.nil (B := B) (I := I) ((a :: v) ++ s)
      have done : Path B I ((a :: v) ++ s) ((rev.reverse ++ [a]) ++ s) 0 :=
        by rw [← e]; exact p
      simpa using done
    · obtain ⟨w,p,g⟩ := grow h a x v rev.reverse s perm ord (by omega)
      obtain ⟨n,hn,path⟩ := ih w (x :: s) p ord (fun c hc => small c (by simp [hc]))
      refine ⟨2+n,?_,g.join path⟩
      simp [List.count_cons,same,Ne.symm same]
      have := List.count_le_length (a := a) (l := rev)
      omega

/-- Sorting to any sorted anagram, starting from any occurrence of its minimum. -/
theorem sorting (h : Facts B I) (w F : Word) (a : Nat) (an : w.Perm F)
    (sorted : Ordered F) (mem : a ∈ F) (small : ∀ c ∈ F, a ≤ c) :
    ∃ n, n ≤ 2 * (F.length - F.count a) ∧ Path B I w F n := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (an.mem_iff.mpr mem)
  subst w
  have rot : Path B I (l ++ a :: r) (a :: (r ++ l)) 0 := Path.rot _ _
  have p := (rot.perm h).symm.trans an
  have t := finish h a F.reverse (r ++ l) [] (by simpa using p)
    (by simpa using sorted) (by simpa using small)
  simp at t
  obtain ⟨n,hn,g⟩ := t
  exact ⟨n,hn,by simpa using rot.join g⟩

/-- The uniform two-way diameter bound for a nonempty content class. -/
theorem diameter (h : Facts B I) (w y : Word) (a : Nat)
    (an : w.Perm y) (mem : a ∈ w) (small : ∀ c ∈ w, a ≤ c) :
    ∃ n, n ≤ 4 * (w.length - w.count a) ∧ Path B I w y n := by
  let le := fun (x y : Nat) => decide (x ≤ y)
  let F := w.mergeSort le
  have p : w.Perm F := (List.mergeSort_perm w le).symm
  have ord : Ordered F := by
    have x := List.sorted_mergeSort (le := le)
      (by simp [le]; intro i j k; omega)
      (by simp [le]; intro i j; omega) w
    simpa [le,F,Ordered] using x
  have m := p.mem_iff.mp mem
  have s : ∀ c ∈ F, a ≤ c := fun c hc => small c (p.mem_iff.mpr hc)
  obtain ⟨i,hi,left⟩ := sorting h w F a p ord m s
  obtain ⟨j,hj,right⟩ := sorting h y F a (an.symm.trans p) ord m s
  refine ⟨i+j,?_,left.join (right.symm h)⟩
  rw [p.length_eq,p.count_eq]
  omega


/-- The literal directed problem. A move uses only one right shift or
    one forward B. This relation makes no assumption of symmetry. -/
inductive Forward (B : Word → Word) : Word → Word → Prop
  | refl (w) : Forward B w w
  | right (u : Word) (a : Nat) : Forward B (u ++ [a]) (a :: u)
  | fwd (w) : Forward B w (B w)
  | join {u v w} (p : Forward B u v) (q : Forward B v w) : Forward B u w

theorem rotateForward (u v : Word) : Forward B (u ++ v) (v ++ u) := by
  induction v generalizing u with
  | nil => simp; exact .refl _
  | cons a v ih =>
    have p := ih (u ++ [a])
    rw [← List.append_assoc] at p
    simpa using p.join (Forward.right (v ++ u) a)

private def powers (B : Word → Word) (w : Word) : Nat → Word
  | 0 => w
  | n+1 => B (powers B w n)

private theorem nextPower (B : Word → Word) (w : Word) (n : Nat) :
    powers B (B w) n = B (powers B w n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powers,ih]

private theorem periodic (inj : ∀ {u v}, B u = B v → u = v) (limit : Nat) (pool : List Word)
    (w : Word) (size : pool.length ≤ limit) (all : ∀ i, powers B w i ∈ pool) :
    ∃ n, B (powers B w n) = w := by
  have hw : w ∈ pool := all 0
  have pos : 0 < pool.length := List.length_pos_of_mem hw
  induction limit generalizing pool w with
  | zero => omega
  | succ k ih =>
    by_cases done : ∃ n, B (powers B w n) = w
    · exact done
    have remain : ∀ i, powers B (B w) i ∈ pool.erase w := by
      intro i
      rw [nextPower, List.mem_erase_of_ne (by intro e; exact done ⟨i,e⟩)]
      exact all (i+1)
    have bound : (pool.erase w).length ≤ k := by rw [List.length_erase_of_mem hw]; omega
    obtain ⟨i,eq⟩ := ih (pool.erase w) (B w) bound remain (remain 0)
      (List.length_pos_of_mem (remain 0))
    rw [nextPower] at eq
    exact ⟨i,inj eq⟩

private def words (alphabet : Word) : Nat → List Word
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map (List.cons a)

private theorem contains (alphabet w : Word) (sub : ∀ a ∈ w, a ∈ alphabet) :
    w ∈ words alphabet w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    rw [List.length_cons,words,List.mem_flatMap]
    exact ⟨a,sub a (by simp),List.mem_map.mpr
      ⟨w,ih (fun c hc => sub c (by simp [hc])),rfl⟩⟩

private theorem returnsTo (inj : ∀ {u v}, B u = B v → u = v)
    (anagram : ∀ u, (B u).Perm u) (w : Word) : ∃ n, B (powers B w n) = w := by
  have all : ∀ i, powers B w i ∈ words w w.length := by
    intro i
    have perm : (powers B w i).Perm w := by
      induction i with
      | zero => exact .refl _
      | succ i ih => exact (anagram _).trans ih
    have e := contains w (powers B w i) (fun _ hx => perm.mem_iff.mp hx)
    rwa [perm.length_eq] at e
  exact periodic inj _ _ w (Nat.le_refl _) all

theorem onto (inj : ∀ {u v}, B u = B v → u = v)
    (anagram : ∀ u, (B u).Perm u) (w : Word) : ∃ u, B u = w := by
  obtain ⟨n,eq⟩ := returnsTo inj anagram w
  exact ⟨powers B w n,eq⟩

theorem inverseForward (h : Facts B I) (w : Word) : Forward B w (I w) := by
  have inj : ∀ {u v}, B u = B v → u = v := by
    intro u v e
    simpa [h.redo] using congrArg I e
  obtain ⟨n,eq⟩ := returnsTo inj h.perm w
  have step : ∀ j, Forward B w (powers B w j) := by
    intro j
    induction j with
    | zero => exact .refl _
    | succ k ih => exact ih.join (.fwd _)
  have e : powers B w n = I w := by simpa [h.redo] using congrArg I eq
  rw [← e]
  exact step n

theorem Path.forward (h : Facts B I) {u v n} (p : Path B I u v n) : Forward B u v := by
  induction p with
  | nil => exact .refl _
  | rot => exact rotateForward _ _
  | fwd => exact .fwd _
  | inv => exact inverseForward h _
  | join _ _ a b => exact a.join b

private theorem least (x : Nat) (xs : Word) :
    ∃ a ∈ x :: xs, ∀ b ∈ x :: xs, a ≤ b := by
  induction xs generalizing x with
  | nil => exact ⟨x,by simp⟩
  | cons y ys ih =>
    obtain ⟨m,hm,le⟩ := ih y
    by_cases e : x ≤ m
    · refine ⟨x,by simp,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|t
      · omega
      · exact Nat.le_trans e (le b t)
    · refine ⟨m,List.mem_cons_of_mem _ hm,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|t
      · omega
      · exact le b t

theorem reachability (h : Facts B I) (w y : Word) : Forward B w y ↔ w.Perm y := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl _
    | right u a => exact List.perm_append_comm (l₁ := u) (l₂ := [a])
    | fwd => exact (h.perm _).symm
    | join _ _ a b => exact a.trans b
  · intro an
    cases w with
    | nil => rw [← an.nil_eq]; exact .refl _
    | cons x xs =>
      obtain ⟨a,mem,small⟩ := least x xs
      obtain ⟨_,_,p⟩ := diameter h _ _ a an mem small
      exact p.forward h

end LinearBBWT
