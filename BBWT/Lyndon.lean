import BBWT.Books
/-! Periodic order and existence of a nonincreasing factorization into
    words minimal among their nontrivial cyclic rotations. -/
namespace LinearBBWT
set_option autoImplicit false
abbrev Stream := Nat → Nat
def Before (s t : Stream) : Prop :=
  ∃ i, (∀ j, j < i → s j = t j) ∧ s i < t i

theorem Before.irrefl {s : Stream} : ¬ Before s s := by
  rintro ⟨i,_,e⟩
  exact Nat.lt_irrefl _ e

theorem Before.trans {s t u : Stream} (h : Before s t) (k : Before t u) : Before s u := by
  obtain ⟨i,p,e⟩ := h
  obtain ⟨j,q,d⟩ := k
  refine ⟨min i j,fun l hl => (p l (by omega)).trans (q l (by omega)),?_⟩
  by_cases a : i < j
  · rw [Nat.min_eq_left (by omega),← q i a]; exact e
  by_cases b : j < i
  · rw [Nat.min_eq_right (by omega),p j b]; exact d
  have : i = j := by omega
  subst j
  simp; omega

theorem Before.asymm {s t : Stream} (h : Before s t) : ¬ Before t s :=
  fun k => Before.irrefl (h.trans k)

theorem tri (s t : Stream) : Before s t ∨ s = t ∨ Before t s := by
  by_cases e : ∃ i, s i ≠ t i
  · obtain ⟨i,h⟩ := e
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : ∃ j, j < i ∧ s j ≠ t j
      · obtain ⟨j,l,n⟩ := early
        exact ih j l n
      simp only [not_exists,not_and,ne_eq,Decidable.not_not] at early
      by_cases l : s i < t i
      · exact .inl ⟨i,early,l⟩
      · exact .inr (.inr ⟨i,fun j hj => (early j hj).symm,by omega⟩)
  · simp only [not_exists, ne_eq, Decidable.not_not] at e
    exact .inr (.inl (funext e))

def pre : Word → Stream → Stream
  | [], s => s
  | c :: w, s => fun i => match i with
    | 0 => c
    | j+1 => pre w s j

def rep (w : Word) : Stream := fun i => (w[i % w.length]?).getD 0

theorem pre_app (u v : Word) (s : Stream) : pre (u ++ v) s = pre u (pre v s) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [pre,ih]

theorem pre_inside (u : Word) (s : Stream) (i : Nat) (lt : i < u.length) :
    pre u s i = (u[i]?).getD 0 := by
  induction u generalizing i with
  | nil => contradiction
  | cons c u ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using lt)

theorem pre_after (u : Word) (s : Stream) (i : Nat) : pre u s (u.length+i) = s i := by
  induction u with
  | nil => simp [pre]
  | cons c u ih => rw [List.length_cons,Nat.succ_add]; exact ih

theorem fixed (u : Word) : pre u (rep u) = rep u := by
  funext i
  by_cases e : i < u.length
  · rw [pre_inside u _ i e]; simp [rep,Nat.mod_eq_of_lt e]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [pre_after]; simp [rep]

theorem closePre (u : Word) (ne : u ≠ []) (s t : Stream) (i : Nat)
    (h : ∀ j, j < i → s j = t j) (j : Nat) (e : j ≤ i) :
    pre u s j = pre u t j := by
  by_cases k : j < u.length
  · rw [pre_inside _ _ _ k,pre_inside _ _ _ k]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
  have := List.length_pos_iff.mpr ne
  rw [pre_after,pre_after,h r (by omega)]

theorem towards (u : Word) (ne : u ≠ []) (s : Stream) :
    Before s (pre u s) ↔ Before s (rep u) := by
  constructor
  · intro l
    rcases tri s (rep u) with h|h|⟨i,p,e⟩
    · exact h
    · rw [h,fixed] at l; exact False.elim (Before.irrefl l)
    · have eq := closePre u ne _ _ i p
      rw [fixed] at eq
      exact False.elim (l.asymm ⟨i,fun j hj => (eq j (by omega)).symm.trans (p j hj),
        by rw [← eq i (by omega)]; exact e⟩)
  · rintro ⟨i,p,e⟩
    have eq := closePre u ne _ _ i p
    rw [fixed] at eq
    exact ⟨i,fun j hj => (p j hj).trans (eq j (by omega)).symm,
      by rw [eq i (by omega)]; exact e⟩

theorem pushOrd (s t : Stream) (x y : Nat) :
    Before (pre [x] s) (pre [y] t) ↔ x < y ∨ x = y ∧ Before s t := by
  constructor
  · rintro ⟨_|i,h,e⟩
    · exact .inl e
    · exact .inr ⟨h 0 (by omega),i,fun j l => h (j+1) (by omega),e⟩
  · rintro (e|⟨rfl,i,h,e⟩)
    · exact ⟨0,fun j l => by omega,e⟩
    · exact ⟨i+1,by rintro (_|j) l; exact rfl; exact h j (by omega),e⟩

theorem preOrd (u : Word) {s t : Stream} : Before (pre u s) (pre u t) ↔ Before s t := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change Before (pre [x] (pre u s)) (pre [x] (pre u t)) ↔ _
    simp [pushOrd,ih]

theorem preFixed {u : Word} (ne : u ≠ []) {s : Stream} (h : pre u s = s) : rep u = s := by
  rcases tri s (rep u) with l | l | ⟨i,p,e⟩
  · have x := (towards u ne s).mpr l
    rw [h] at x; exact False.elim (Before.irrefl x)
  · exact l.symm
  · have eq := closePre u ne _ _ i p i (Nat.le_refl i)
    rw [fixed,h] at eq
    omega

theorem leftCompare {u v : Word} (a : u ≠ []) (b : v ≠ []) :
    Before (rep u) (rep (u ++ v)) ↔ Before (rep u) (rep v) := by
  rw [← towards (u ++ v) (by simp [a]),pre_app,← towards v b]
  exact (by have t := preOrd u (s := rep u) (t := pre v (rep u)); rwa [fixed] at t)

theorem rightCompare {u v : Word} (a : u ≠ []) (_b : v ≠ []) :
    Before (rep (u ++ v)) (rep v) ↔ Before (rep u) (rep v) := by

  have e : Before (rep v) (rep (u ++ v)) ↔ Before (rep v) (rep u) := by
    rw [← towards (u ++ v) (by simp [a]),pre_app,fixed, towards u a]
  have eq : rep (u ++ v) = rep v ↔ rep u = rep v := by
    have fix := fixed (u ++ v)
    rw [pre_app] at fix
    constructor
    · intro k
      rw [k,fixed] at fix
      exact preFixed a fix
    · intro k
      apply preFixed (by simp [a])
      rw [pre_app,fixed,← k,fixed]
  rcases tri (rep u) (rep v) with h|h|h
  · rcases tri (rep (u ++ v)) (rep v) with l|l|l
    · exact iff_of_true l h
    · rw [eq.mp l] at h; exact False.elim (Before.irrefl h)
    · exact False.elim (h.asymm (e.mp l))
  · rw [eq.mpr h,h]
  · exact iff_of_false (e.mpr h).asymm h.asymm

def Lyndon (w : Word) : Prop :=
  w ≠ [] ∧ ∀ u v : Word, w = u ++ v → u ≠ [] → v ≠ [] → Before (rep w) (rep v)

theorem rotation {w : Word} (h : Lyndon w) (u v : Word) (e : w = u ++ v)
    (a : u ≠ []) (b : v ≠ []) : Before (rep w) (pre v (rep w)) :=
  (towards v b _).mpr (h.2 u v e a b)

theorem single (c : Nat) : Lyndon [c] := by
  refine ⟨by simp,?_⟩
  intro u v e a b
  have lu := List.length_pos_iff.mpr a
  have lv := List.length_pos_iff.mpr b
  have t := congrArg List.length e
  simp at t
  omega

theorem mergeFactors {u v : Word} (p : Lyndon u) (q : Lyndon v)
    (lt : Before (rep u) (rep v)) : Lyndon (u ++ v) := by
  have a := p.1
  have b := q.1
  have upper := (rightCompare a b).mpr lt
  refine ⟨by simp [a],?_⟩
  intro i j e ni nj
  rcases List.append_eq_append_iff.mp e with ⟨z,uz,vz⟩|⟨z,iz,jz⟩
  · by_cases nz : z = []
    · rw [vz,nz,List.nil_append] at upper ⊢; exact upper
    exact upper.trans (q.2 z j vz nz nj)
  · by_cases nz : z = []
    · rw [jz,nz,List.nil_append]; exact upper
    have uz := p.2 i z iz ni nz
    have small : Before (rep i) (rep u) := by
      have l := (rightCompare ni nz).mp (by rwa [← iz])
      rw [iz]; exact (leftCompare ni nz).mpr l
    have yz : Before (rep u) (rep j) := by
      rw [jz]
      rcases tri (rep z) (rep v) with k|k|k
      · exact uz.trans ((leftCompare nz b).mpr k)
      · have fix : rep (z ++ v) = rep v := by
          apply preFixed (by simp [nz])
          rw [pre_app,fixed,← k,fixed]
        rwa [fix]
      · have h := (towards (z ++ v) (by simp [nz]) (rep v))
        rw [pre_app,fixed,towards z nz] at h
        exact lt.trans (h.mp k)
    rw [e]
    exact (rightCompare ni nj).mpr (small.trans yz)

/-- A list in ordinary text order. -/
def Chain (fs : List Word) : Prop :=
  (∀ w ∈ fs, Lyndon w) ∧ fs.Pairwise (fun u v => ¬ Before (rep u) (rep v))

theorem insertFactor (fs : List Word) (chain : Chain fs) (u : Word) (hu : Lyndon u) :
    ∃ ys : List Word, Chain ys ∧ ys.flatten = u ++ fs.flatten := by
  induction fs generalizing u with
  | nil => exact ⟨[u],by simp [Chain,hu]⟩
  | cons v fs ih =>
    have hv := chain.1 v (by simp)
    obtain ⟨between,tail⟩ := List.pairwise_cons.mp chain.2
    by_cases c : Before (rep u) (rep v)
    · obtain ⟨ys,proof,eq⟩ := ih ⟨fun x hx => chain.1 x (by simp [hx]),tail⟩
        _ (mergeFactors hu hv c)
      exact ⟨ys,proof,by simpa using eq⟩
    refine ⟨u :: v :: fs,⟨?_,List.pairwise_cons.mpr ⟨?_,chain.2⟩⟩,rfl⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|e
      · exact hu
      · exact chain.1 x e
    · intro x hx l
      rcases List.mem_cons.mp hx with rfl|e
      · exact c l
      rcases tri (rep u) (rep v) with h|h|h
      · exact c h
      · rw [h] at l; exact between x e l
      · exact between x e (h.trans l)

theorem factorization (w : Word) : ∃ fs : List Word, Chain fs ∧ fs.flatten = w := by
  induction w with
  | nil => exact ⟨[],by simp [Chain]⟩
  | cons x w ih =>
    obtain ⟨fs,h,rfl⟩ := ih
    exact insertFactor fs h [x] (single x)
end LinearBBWT
