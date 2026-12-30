import BBWT.Lyndon
/-! All rotations of the factors, with a copy number to break ties. -/
namespace LinearBBWT
set_option autoImplicit false
structure Key where
  seq : Stream
  tag : Nat
  size : Nat

def Key.start (x : Key) := x.seq 0
def Key.last (x : Key) := x.seq (x.size - 1)
def Key.prev (x : Key) : Key := ⟨pre [x.last] x.seq,x.tag,x.size⟩
def earlier (x y : Key) :=
  Before x.seq y.seq ∨ (x.seq = y.seq ∧
    (x.tag < y.tag ∨ (x.tag = y.tag ∧ x.size < y.size)))

theorem early_irrefl (x : Key) : ¬ earlier x x := by simp [earlier,Before.irrefl]
theorem early_trans {x y z : Key} (a : earlier x y) (b : earlier y z) : earlier x z := by
  rcases a with a|⟨a,i⟩ <;> rcases b with b|⟨b,j⟩
  · exact .inl (a.trans b)
  · exact .inl (by rwa [← b])
  · exact .inl (by rwa [a])
  · exact .inr ⟨a.trans b,by omega⟩

theorem early_tri (x y : Key) : earlier x y ∨ x = y ∨ earlier y x := by
  rcases tri x.seq y.seq with a|a|a
  · exact .inl (.inl a)
  · by_cases l : x.tag < y.tag ∨ x.tag = y.tag ∧ x.size < y.size
    · exact .inl (.inr ⟨a,l⟩)
    by_cases g : y.tag < x.tag ∨ y.tag = x.tag ∧ y.size < x.size
    · exact .inr (.inr (.inr ⟨a.symm,g⟩))
    have h : x.tag = y.tag := by omega
    have e : x.size = y.size := by omega
    cases x; cases y
    simp_all
  · exact .inr (.inr (.inl a))

theorem early_start {x y : Key} (a : earlier x y) : x.start ≤ y.start := by
  unfold Key.start
  rcases a with ⟨i,p,e⟩|⟨eq,_⟩
  · by_cases h : i = 0
    · subst i; omega
    · rw [p 0 (by omega)]; exact Nat.le_refl _
  · rw [eq]; exact Nat.le_refl _

/-- Row order after moving the preceding letter to the front is exactly
    stable order on preceding letters, including equal rotations. -/
theorem prev_order (x y : Key) :
    earlier x.prev y.prev ↔ x.last < y.last ∨ x.last = y.last ∧ earlier x y := by
  have eq : pre [x.last] x.seq = pre [y.last] y.seq ↔ x.last = y.last ∧ x.seq = y.seq := by
    constructor
    · intro e
      exact ⟨congrFun e 0,funext (fun i => congrFun e (i+1))⟩
    · rintro ⟨a,b⟩; rw [a,b]
  simp only [earlier,Key.prev,pushOrd,eq,and_or_left,and_assoc,or_assoc]

def key (w : Word) (tag : Nat) (v : Word) : Key :=
  ⟨pre v (rep w),tag,w.length⟩

theorem cyclicStep (w : Word) (k c : Nat) (u v : Word) (h : w = u ++ c :: v) :
    (key w k v).prev = key w k (c :: v) := by
  have e : (key w k v).last = c := by
    change pre v (rep w) (w.length-1) = c
    have l : w.length-1 = v.length+u.length := by rw [h]; simp; omega
    have b : u.length < w.length := by rw [h]; simp
    rw [l,pre_after]
    unfold rep
    rw [Nat.mod_eq_of_lt b,h,List.getElem?_append_right (by omega)]
    simp
  unfold Key.prev
  rw [e]
  rfl

/-- Traversal in reverse text order. The parameter r is the unvisited
    prefix in reverse. Each emitted key represents one actual rotation. -/
def rotations (w : Word) (k : Nat) : Word → Word → List Key
  | [], _ => []
  | c :: r, v => key w k (c :: v) :: rotations w k r (c :: v)

theorem spelling (w : Word) (k : Nat) (r v : Word) :
    (rotations w k r v).map Key.start = r := by
  induction r generalizing v with
  | nil => rfl
  | cons c r ih => simp only [rotations,List.map_cons,ih]; rfl

theorem tags (w : Word) (k : Nat) (r v : Word) :
    ∀ x ∈ rotations w k r v, x.tag = k := by
  induction r generalizing v with
  | nil => simp [rotations]
  | cons c r ih =>
    intro x h
    rcases List.mem_cons.mp h with e|e
    · subst x; rfl
    · exact ih _ x e

def root (w : Word) (k : Nat) : Key := key w k []
theorem circuit {w : Word} (h : Lyndon w) (k : Nat) (r v : Word)
    (e : w = r.reverse ++ v) (ne : r ≠ []) :
    ∃ t, rotations w k r v = t ++ [root w k] ∧
      (key w k v :: t).map Key.prev = t ++ [root w k] ∧
      ∀ i ∈ t, earlier (root w k) i := by
  induction r generalizing v with
  | nil => contradiction
  | cons c r ih =>
    simp at e
    have step := cyclicStep _ k _ _ _ e
    by_cases z : r = []
    · subst r
      simp only [List.reverse_nil,List.nil_append] at e
      have eq : key w k (c :: v) = root w k := by
        have q : pre (c :: v) (rep w) = rep w := by rw [← e,fixed]
        unfold root key; rw [q]; rfl
      refine ⟨[],?_,?_,by simp⟩
      · simp [rotations,eq]
      · simp [step,eq]
    obtain ⟨t,tour,edges,lt⟩ := ih (c :: v) e z
    refine ⟨key w k (c :: v) :: t,by simp [rotations,tour],?_,?_⟩
    · rw [List.map_cons,step,edges]; rfl
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|b
      · exact .inl (rotation h _ _ e (by simpa using z) (by simp))
      · exact lt i b

theorem loopDistinct {m : Key} {t : List Key} (cycle : Loop Key.prev m t)
    (min : ∀ i ∈ t, earlier m i) : (t ++ [m]).Nodup := by
  have notin : m ∉ t := fun ht => early_irrefl m (min m ht)
  suffices claim : ∀ (u : List Key) (x : Key),
      (x :: u).map Key.prev = u ++ [m] → m ∉ u → (u ++ [m]).Nodup from
    claim t m cycle notin
  intro u
  induction u with
  | nil => simp
  | cons c u ih =>
    intro x h nm
    have e : (c :: u).map Key.prev = u ++ [m] := (List.cons.inj h).2
    have n : m ∉ u := fun h => nm (List.mem_cons_of_mem _ h)
    have nd := ih c e n
    have nc : c ≠ m := fun q => nm (by simp [q])
    have b : (c :: u).Nodup := by
      have p : ((c :: u).map Key.prev).Nodup := by rwa [e]
      exact p.of_map _ (fun _ _ nh e => nh (congrArg _ e))
    simp only [List.cons_append,List.nodup_cons,List.mem_append,List.mem_singleton]
    exact ⟨fun h => h.elim (List.nodup_cons.mp b).1 nc,nd⟩


def table : Nat → List Word → List Key
  | _, [] => []
  | k, w :: fs => rotations w k w.reverse [] ++ table (k+1) fs

theorem spellTable (fs : List Word) (k : Nat) :
    (table k fs).reverse.map Key.start = fs.reverse.flatten := by
  induction fs generalizing k with
  | nil => rfl
  | cons w fs ih =>
    rw [table,List.reverse_append,List.map_append,ih,List.map_reverse,spelling]
    simp

def Increasing (fs : List Word) : Prop :=
  (∀ w ∈ fs, Lyndon w) ∧ fs.Pairwise (fun u v => ¬ Before (rep v) (rep u))

theorem assembled {fs : List Word} (ok : Increasing fs) (k : Nat) :
    Book Key.prev earlier (table k fs) ∧ (table k fs).Nodup ∧
    ∀ x ∈ table k fs, k ≤ x.tag ∧ ∃ v ∈ fs, x = root v x.tag ∨ earlier (root v x.tag) x := by
  induction fs generalizing k with
  | nil => exact ⟨.empty,by simp [table]⟩
  | cons w fs ih =>
    have h := ok.1 w (by simp)
    obtain ⟨left,order⟩ := List.pairwise_cons.mp ok.2
    obtain ⟨album,distinct,other⟩ := ih ⟨fun x hx => ok.1 x (by simp [hx]),order⟩ (k+1)
    obtain ⟨t,tour,edges,lt⟩ := circuit h k w.reverse [] (by simp) (by simpa using h.1)
    have cyc : Loop Key.prev (root w k) t := edges
    have nd := loopDistinct cyc lt
    have tag : ∀ i ∈ t ++ [root w k], i.tag = k := by rw [← tour]; exact tags _ _ _ _
    have smaller : ∀ x ∈ table (k+1) fs, earlier (root w k) x := by
      intro x hx
      obtain ⟨l,v,hv,comp⟩ := other x hx
      have lo : earlier (root w k) (root v x.tag) := by
        rcases tri (rep w) (rep v) with e|e|e
        · exact .inl e
        · exact .inr ⟨e,.inl l⟩
        · exact False.elim (left v hv e)
      rcases comp with a|a
      · exact a.symm ▸ lo
      · exact early_trans lo a
    rw [table,tour]
    refine ⟨.more cyc (fun i hi => (List.mem_append.mp hi).elim (lt i) (smaller i)) album,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨nd,distinct,?_⟩
      intro x hx y hy eq
      subst y
      have a := tag _ hx
      have b := (other x hy).1
      omega
    · intro x hx
      rcases List.mem_append.mp hx with e|e
      · rw [tag _ e]
        refine ⟨Nat.le_refl _,w,by simp,?_⟩
        rcases List.mem_append.mp e with m|m
        · exact .inr (lt _ m)
        · exact .inl (List.mem_singleton.mp m)
      · obtain ⟨l,v,hv,c⟩ := other x e
        exact ⟨by omega,v,List.mem_cons_of_mem _ hv,c⟩

noncomputable section
open Classical
def sortedKeys (xs : List Key) : List Key :=
  xs.mergeSort (fun x y => decide (¬ earlier y x))

theorem orderTable (xs : List Key) (nd : xs.Nodup) :
    (sortedKeys xs).Perm xs ∧ (sortedKeys xs).Pairwise earlier := by
  let le := fun (x y : Key) => decide (¬ earlier y x)
  have p := List.mergeSort_perm xs le
  have weak := List.sorted_mergeSort (le := le)
    (by
      simp only [le,decide_eq_true_eq]
      intro x y z a b c
      rcases early_tri z y with h|h|h
      · exact b h
      · subst y; exact a c
      · exact a (early_trans h c))
    (by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      intro x y
      exact or_iff_not_imp_left.mpr fun h e =>
        early_irrefl _ (early_trans e (Classical.byContradiction h))) xs
  have distinct := p.nodup_iff.mpr nd
  refine ⟨p,?_⟩
  have both := weak.and distinct
  apply both.imp
  intro i j hj
  rcases early_tri i j with e|e|e
  · exact e
  · exact False.elim (hj.2 e)
  · exact False.elim ((of_decide_eq_true hj.1) e)

/-- The BBWT definition. Factor, sort periodic rotations and read the last
    column. Tag zero is assigned to the rightmost Lyndon factor. -/
def factors (w : Word) : List Word := (factorization w).choose
def matrix (w : Word) := table 0 (factors w).reverse
def bbwt (w : Word) := (sortedKeys (matrix w)).map Key.last

theorem matrix_ok (w : Word) :
    Book Key.prev earlier (matrix w) ∧ (matrix w).Nodup ∧ (matrix w).reverse.map Key.start = w := by
  have h : Chain (factors w) ∧ (factors w).flatten = w := (factorization w).choose_spec
  have inc : Increasing (factors w).reverse :=
    ⟨fun x hx => h.1.1 _ (by simpa using hx),List.pairwise_reverse.mpr h.1.2⟩
  obtain ⟨b,n,_⟩ := assembled inc 0
  exact ⟨b,n,by rw [matrix,spellTable,List.reverse_reverse,h.2]⟩
end
end LinearBBWT
