import BBWT.Inversion
/-! Auditable connections between the construction and the usual specification.
    Omega comparison means lexicographic comparison after infinite repetition. -/
namespace LinearBBWT
set_option autoImplicit false

theorem rotatedStream (u v : Word) (b : v ≠ []) :
    pre v (rep (u ++ v)) = rep (v ++ u) := by
  apply Eq.symm
  apply preFixed (by simp [b])
  rw [pre_app v u,← pre_app u v,fixed]

theorem lyndonIff (w : Word) :
    Lyndon w ↔ w ≠ [] ∧ ∀ u v : Word, w = u ++ v → u ≠ [] → v ≠ [] →
      Before (rep w) (rep (v ++ u)) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro u v e a b
    rw [← rotatedStream _ _ b,← e]
    exact rotation h u v e a b
  · rintro ⟨h,lt⟩
    refine ⟨h,?_⟩
    intro u v e a b
    rw [← towards v b,e,rotatedStream _ _ b]
    rw [← e]; exact lt _ _ e a b

/-- Literal rotations, cutting after the prefix that remains on the left. -/
def conjugates : Word → Word → List Word
  | [], _ => []
  | c :: r, v => (c :: v ++ r.reverse) :: conjugates r (c :: v)

def asKey (tag : Nat) (w : Word) : Key := ⟨rep w,tag,w.length⟩

theorem literalRows (tag : Nat) (r v : Word) :
    rotations (r.reverse ++ v) tag r v = (conjugates r v).map (asKey tag) := by
  induction r generalizing v with
  | nil => rfl
  | cons c r ih =>
    rw [rotations,conjugates,List.map_cons]
    have eq : (c :: r).reverse ++ v = r.reverse ++ c :: v := by simp
    rw [eq,ih]
    have h := rotatedStream r.reverse (c :: v) (by simp)
    rw [key,h]
    simp [asKey, Nat.add_comm]; omega

theorem completeRows (w : Word) (tag : Nat) :
    rotations w tag w.reverse [] = (conjugates w.reverse []).map (asKey tag) := by
  simpa using literalRows tag w.reverse []

theorem literalLast (w : Word) (tag : Nat) (a : Nat) :
    (asKey tag (w ++ [a])).last = a := by
  have sm : w.length < (w ++ [a]).length := by simp
  change rep (w ++ [a]) ((w ++ [a]).length-1) = a
  rw [show (w ++ [a]).length-1 = w.length by simp,rep,Nat.mod_eq_of_lt sm,atHead]
  rfl

theorem preceding (w : Word) (nw : w ≠ []) (k : Nat) (hk : k > 0) :
    rep w (w.length * k - 1) = rep w (w.length - 1) := by
  have l := List.length_pos_iff.mpr nw
  have e : w.length * k - 1 = w.length * (k-1) + (w.length-1) := by
    obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le hk
    rw [er,Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_one]; omega
  unfold rep; rw [e,Nat.mul_add_mod]

theorem ties (w v : Word) (h : w ≠ []) (g : v ≠ []) (a b : Nat) (e : rep w = rep v) :
    (asKey a w).last = (asKey b v).last := by
  change rep w (w.length-1) = rep v (v.length-1)
  rw [← preceding w h _ (List.length_pos_iff.mpr g),
      ← preceding v g _ (List.length_pos_iff.mpr h),Nat.mul_comm,e]

/-- Every valid choice of nonincreasing Lyndon factorization produces
    exactly the same BBWT. This removes any dependence on Classical.choose. -/
theorem arbitraryFactors (fs : List Word) (h : Chain fs) :
    bbwt fs.flatten = (sortedKeys (table 0 fs.reverse)).map Key.last := by
  have inc : Increasing fs.reverse :=
    ⟨fun x hx => h.1 _ (by simpa using hx),List.pairwise_reverse.mpr h.2⟩
  obtain ⟨b,n,_⟩ := assembled inc 0
  obtain ⟨p,ord⟩ := orderTable _ n
  obtain ⟨c,e,_⟩ := certify b ord p
  apply encode_of_decode
  exact ⟨_,_,c,by rw [e,spellTable,List.reverse_reverse]⟩

end LinearBBWT
