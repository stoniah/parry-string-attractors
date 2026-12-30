import BBWT.notes.Five

/-! Strict descent. The lower bound excludes every smaller anagram. -/
namespace LinearBBWT.Strict
open Descent Five
set_option autoImplicit false

def shuffles : Nat → Word → List Word
  | 0, _ => [[]]
  | n+1, w => w.flatMap fun a => (shuffles n (w.erase a)).map (a :: ·)

theorem shuffled {w y : Word} {n : Nat} (h : y.Perm w) (e : y.length = n) :
    y ∈ shuffles n w := by
  induction n generalizing y w with
  | zero => simp [shuffles,List.length_eq_zero_iff.mp e]
  | succ n ih =>
    cases y with
    | nil => simp at e
    | cons a t =>
      rw [shuffles]
      refine List.mem_flatMap.mpr ⟨a,h.mem_iff.mp (by simp),List.mem_map.mpr ⟨t,?_,rfl⟩⟩
      exact ih (by simpa using h.erase a) (by simpa using e)

def smaller : Word → List Word
  | [] => []
  | a::w => (smaller w).map (a :: ·) ++
      (w.filter (· < a)).flatMap fun b =>
        (shuffles w.length ((a :: w).erase b)).map (b :: ·)

theorem exhaustive {w y : Word} (h : y.Perm w) (lt : y < w) : y ∈ smaller w := by
  induction w generalizing y with
  | nil => cases h.eq_nil; simp at lt
  | cons a w ih =>
    cases y with
    | nil => have := h.length_eq; simp at this
    | cons b t =>
      rw [smaller,List.mem_append]
      rcases List.cons_lt_cons_iff.mp lt with l|⟨rfl,l⟩
      · have mem := h.mem_iff.mp (List.mem_cons_self (a := b) (l := t))
        have m := (List.mem_cons.mp mem).resolve_left (Nat.ne_of_lt l)
        right
        refine List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨m,by simpa using l⟩,
          List.mem_map.mpr ⟨t,?_,rfl⟩⟩
        exact shuffled (by simpa using h.erase b) (by simpa using h.length_eq)
      · exact .inl (List.mem_map.mpr ⟨_,ih h.cons_inv l,rfl⟩)

def reject (hit : Word → Bool) : Nat → Word → Bool
  | 0, w => (spins w).all fun t => !hit t
  | k+1, w => (spins w).all fun t =>
      !hit t && verify (forward t) t && reject hit k (forward t)

theorem reject_sound (hit : Word → Bool) {k : Nat} {x : Word} (h : reject hit k x) :
    Visit bbwt (fun w => hit w = false) k x := by
  induction k generalizing x with
  | zero =>
    rw [Visit]; intro a b e; subst x
    rw [reject] at h
    simpa using List.all_eq_true.mp h _ (spin_mem a b)
  | succ k ih =>
    rw [Visit]; intro a b e; subst x
    rw [reject] at h
    have d := List.all_eq_true.mp h _ (spin_mem a b)
    simp only [Bool.and_eq_true] at d
    have e : bbwt (b++a) = forward (b++a) :=
      (congrArg bbwt (verify_sound _ _ d.1.2)).symm.trans (rightInverse _)
    rw [e]
    exact ⟨by simpa using d.1.1, ih d.2⟩

def certificateFor (x : Word) (targets : List Word) (k : Nat) : Bool :=
  let ws := targets.flatMap (collect k)
  let hit := (Std.HashSet.ofList ws).contains
  (smaller x).all targets.contains && targets.all (validBack k) &&
    ws.all hit && reject hit k x

theorem lower {x y : Word} {targets : List Word} {k m : Nat}
    (h : certificateFor x targets k) (p : Walk bbwt x y m) (lt : y < x) :
    2*k < m := by
  have perm : y.Perm x := by
    clear h lt
    induction p with
    | nil => exact List.Perm.refl _
    | rot => exact List.perm_append_comm
    | fwd w | inv w => exact preserves w
    | join _ _ ih jh => exact jh.trans ih
  let ws := targets.flatMap (collect k)
  let hit := (Std.HashSet.ofList ws).contains
  change ((smaller x).all targets.contains && targets.all (validBack k) &&
    ws.all hit && reject hit k x) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨sub,valid⟩,incl⟩,front⟩ := h
  have mem : y ∈ targets := by simpa using List.all_eq_true.mp sub _ (exhaustive perm lt)
  have b := cover ws (List.all_eq_true.mp valid _ mem)
    (fun z hz => List.mem_flatMap.mpr ⟨y,mem,hz⟩)
  apply Classical.byContradiction
  intro small
  obtain ⟨z,l,r⟩ := Five.split p (min m k) (by omega)
  obtain ⟨a,c,e,inws⟩ := (Visit.walk (Five.reverse r) b (by omega)).here
  have rot : Walk bbwt z (c ++ a) 0 := by rw [e]; exact .rot _ _
  have bad := (Visit.walk (l.join rot) (reject_sound hit front) (by omega)).here
  have good := List.all_eq_true.mp incl _ inws
  rw [good] at bad
  contradiction

def prefixWord : Word := [0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3]
def startWord := prefixWord ++ [4,3,4]
def sortedWord := prefixWord ++ [3,4,4]

theorem nine {y : Word} {m : Nat} (p : Walk bbwt startWord y m) (lt : y < startWord) :
    9 ≤ m :=
  lower (targets := [sortedWord]) (k := 4) (by native_decide) p lt

def path9 : List (Nat × Nat) :=
  [(1,2),(3,0),(15,4),(13,17),(12,12),(11,19),(6,5),(1,17),(5,0)]

theorem upper : Walk bbwt startWord sortedWord 9 ∧ sortedWord < startWord :=
  ⟨replay path9 (by native_decide), by decide +kernel⟩

#print axioms lower
#print axioms nine
#print axioms upper
end LinearBBWT.Strict
