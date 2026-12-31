import BBWT.Lyndon

/-! A strict periodic comparison of two positions, earlier against later,
    implies the same strict comparison for ordinary suffixes. -/
namespace LinearBBWT.RowOrder
set_option autoImplicit false

def linear (w : Word) : Stream := pre w (fun _ => 0)

private theorem chainBound {a : Word} {fs : List Word} (h : Chain (a :: fs)) :
    ¬ Before (rep a) (linear fs.flatten) := by
  induction fs generalizing a with
  | nil =>
    rintro ⟨i,_,e⟩
    exact Nat.not_lt_zero _ e
  | cons b fs ih =>
    obtain ⟨le,t⟩ := List.pairwise_cons.mp h.2
    have low := ih (a := b) ⟨fun w hw => h.1 w (List.mem_cons_of_mem _ hw), t⟩
    have less : ¬ Before (rep b) (linear (b :: fs).flatten) := by
      change ¬ Before (rep b) (pre (b ++ fs.flatten) _)
      rw [pre_app]
      intro e
      apply low
      apply (preOrd b).mp
      rwa [fixed]
    have ab := le b (by simp)
    rcases tri (rep a) (rep b) with q|q|q
    · contradiction
    · rwa [q]
    · exact fun r => less (q.trans r)

private theorem atOffset {a l u : Word} (ha : Lyndon a) (dec : a = l ++ u)
    (n : Nat) : ∃ x y, a = x ++ y ∧
      (fun i => pre u (rep a) (n+i)) = pre y (rep a) := by
  induction n with
  | zero => exact ⟨l,u,dec,by simp⟩
  | succ n ih =>
    obtain ⟨x,y,d,e⟩ := ih
    have shift : (fun i => pre u (rep a) (n+1+i)) = fun i => pre y (rep a) (i+1) := by
      funext i
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using congrFun e (i+1)
    rw [shift]
    cases y with
    | cons c t => exact ⟨x ++ [c],t,by simp [d],rfl⟩
    | nil =>
      obtain ⟨c,t,q⟩ := List.exists_cons_of_ne_nil ha.1
      refine ⟨[c],t,q,?_⟩
      change (fun i => rep a (i+1)) = _
      conv => lhs; enter [i]; rw [← fixed a]; arg 1; rw [q]
      rfl

private theorem rotationBound {a l u : Word} (ha : Lyndon a) (dec : a = l ++ u) :
    ¬ Before (pre u (rep a)) (rep a) := by
  by_cases z : u = []
  · rw [z]; exact Before.irrefl
  by_cases p : l = []
  · have eq : a = u := by simpa [p] using dec
    rw [← eq, fixed]
    exact Before.irrefl
  exact (rotation ha l u dec p z).asymm

/-- Write a=l++u and b=l'++v for the two factors. The second row is
    v followed by b^ω. Its continuation after v can be replaced arbitrarily. -/
theorem mismatch {a l u b v : Word} (ha : Lyndon a) (dec : a = l ++ u)
    (ab : ¬ Before (rep a) (rep b)) (cmp : Before (pre u (rep a)) (pre v (rep b))) :
    ∃ i, i < v.length ∧ (∀ j, j < i → pre u (rep a) j = pre v (rep b) j) ∧
      pre u (rep a) i < pre v (rep b) i := by
  obtain ⟨i,h,e⟩ := cmp
  by_cases early : i < v.length
  · exact ⟨i,early,h,e⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
  have tail : Before (fun j => pre u (rep a) (v.length+j)) (rep b) := by
    refine ⟨r,?_,?_⟩
    · intro j hj
      simpa [pre_after] using h (v.length+j) (by omega)
    · simpa [pre_after] using e
  obtain ⟨x,y,q,eq⟩ := atOffset ha dec v.length
  rw [eq] at tail
  have lower := rotationBound ha q
  rcases tri (rep a) (rep b) with bad|same|lt
  · contradiction
  · rw [← same] at tail; contradiction
  · exact False.elim (lower (tail.trans lt))

/-- The suffix after u is a list of subsequent factors. The suffix after v
    is arbitrary. Zero padding represents finite comparison on positive ranks. -/
theorem suffixOrder {a l u b v : Word} {fs : List Word}
    (chain : Chain (a :: fs)) (dec : a = l ++ u)
    (ab : ¬ Before (rep a) (rep b))
    (cmp : Before (pre u (rep a)) (pre v (rep b))) (w : Word) :
    Before (linear (u ++ fs.flatten)) (linear (v ++ w)) := by
  obtain ⟨i,hi,h,e⟩ := mismatch (chain.1 a (by simp)) dec ab cmp
  have right : Before (pre u (rep a)) (linear (v ++ w)) := by
    unfold linear
    rw [pre_app]
    refine ⟨i,?_,?_⟩
    · intro j hj
      rw [h j hj,pre_inside _ _ _ (by omega),pre_inside _ _ _ (by omega)]
    · rwa [pre_inside _ _ _ hi] at e ⊢
  have low : ¬ Before (pre u (rep a)) (linear (u ++ fs.flatten)) := by
    unfold linear
    rw [pre_app,preOrd]
    exact chainBound chain
  rcases tri (pre u (rep a)) (linear (u ++ fs.flatten)) with bad|eq|less
  · contradiction
  · rwa [← eq]
  · exact less.trans right

#print axioms mismatch
#print axioms suffixOrder
end LinearBBWT.RowOrder
