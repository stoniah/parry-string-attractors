import PeriodDoubling

/-! A sharp three-mark bound on all factors of the period-doubling word.
    An interval (l,r] uses absolute one-based endpoints. -/
namespace PeriodDoubling.Factors
open Parry
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {l r n a b c : Nat}

-- One set covers all four intervals obtained by optionally dropping the
-- first and/or last letter. A repeated mark is allowed.
def Shared (l r a b c : Nat) : Prop :=
  (l < a ∧ a ≤ r ∧ l < b ∧ b ≤ r ∧ l < c ∧ c ≤ r) ∧
  ∀ i k, l ≤ i → 0 < k → i+k ≤ r →
    ∃ j, l ≤ j ∧ j+k ≤ r ∧ (l<i → l<j) ∧ (i+k<r → j+k<r) ∧
      Same pd i j k ∧ (Hit j k a ∨ Hit j k b ∨ Hit j k c)

theorem oneInFour (s : Nat) : ∃ i, s ≤ i ∧ i < s+4 ∧ pd i = true := by
  let j := (s+2)/4
  refine ⟨2*(2*j)+1, ?_, ?_, ?_⟩
  · unfold j; omega
  · unfold j; omega
  · rw [odd, even]; rfl

theorem liftShared (len : l+10 ≤ r) (h : Shared (l/2) (r/2) a b c) :
    Shared l r (2*a) (2*b) (2*c) := by
  obtain ⟨bounds, cover⟩ := h
  refine ⟨by omega, ?_⟩
  intro i k il kp ir
  by_cases e : (i+k)/2=i/2
  · -- The singleton zero projects to the empty word. Use a marked
    -- parent one with enough room on each side.
    have hk : k=1 := by omega
    obtain ⟨u, ulo, uhi, val⟩ := oneInFour ((l+1)/2)
    obtain ⟨j, jl, jr, left, right, hs, hit⟩ := cover u 1 (by omega) (by omega) (by omega)
    have v := hs 0 (by omega)
    simp only [Nat.add_zero, val] at v
    refine ⟨2*j+1, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro t ht
      rw [show t=0 by omega, Nat.add_zero, Nat.add_zero, odd, ← v, zero (by omega)]
      rfl
    · unfold Hit at *
      omega
  obtain ⟨j, jl, jr, left, right, hs, hit⟩ :=
    cover (i/2) ((i+k)/2-i/2) (by omega) (by omega) (by omega)
  refine ⟨2*j+i%2, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro t ht
    by_cases par : (i+t)%2 = 0
    · exact (zero par).trans (zero (by omega)).symm
    · have u := hs ((i+t)/2-i/2) (by omega)
      rw [show i+t=2*(i/2+((i+t)/2-i/2))+1 by omega,
          show 2*j+i%2+t=2*(j+((i+t)/2-i/2))+1 by omega, odd, odd, u]
  · unfold Hit at *
    omega

-- Small intervals. Quantify over all fillings of the even positions,
-- a superset of the possible period-doubling factors.
def Works (w : Stream) (n : Nat) (p : Nat × Nat × Nat) : Prop :=
  let (a,b,c) := p
  (0 < a ∧ a ≤ n ∧ 0 < b ∧ b ≤ n ∧ 0 < c ∧ c ≤ n) ∧
  ∀ i k : Fin 10, 0 < k.val → i.val + k.val ≤ n →
    ∃ j : Fin 10, j.val + k.val ≤ n ∧ (0<i.val → 0<j.val) ∧
      (i.val+k.val<n → j.val+k.val<n) ∧
      (∀ t : Fin k.val, w (i.val+t.val) = w (j.val+t.val)) ∧
      (Hit j.val k.val a ∨ Hit j.val k.val b ∨ Hit j.val k.val c)

local instance decEx {k : Nat} (p : Fin k → Prop) [DecidablePred p] : Decidable (∃ i, p i) := by
  apply decidable_of_iff _ Classical.not_forall_not

instance (w : Stream) (n : Nat) (p : Nat × Nat × Nat) : Decidable (Works w n p) := by
  rcases p with ⟨a,b,c⟩
  unfold Works Hit
  dsimp only
  infer_instance

def menu : Nat → Bool → List (Nat × Nat × Nat)
  | 1, _ => [(1,1,1)]
  | 2, _ => [(1,1,2)]
  | 3, _ => [(1,2,3)]
  | 4, false => [(2,3,4)]
  | 4, true => [(1,2,3)]
  | 5, false => [(2,3,4)]
  | 5, true => [(1,3,4),(1,2,5)]
  | 6, false => [(2,4,5),(3,5,6)]
  | 6, true => [(2,3,5),(1,2,5)]
  | 7, false => [(2,4,6),(4,5,7)]
  | 7, true => [(3,5,6),(1,2,7),(2,3,6)]
  | 8, false => [(3,4,6),(2,3,8)]
  | 8, true => [(3,5,6),(1,4,7)]
  | 9, false => [(3,6,8),(2,4,7)]
  | 9, true => [(3,5,7),(2,5,9),(1,5,9)]
  | _, _ => []

def found (w : Stream) (n : Nat) (p : Bool) :=
  (menu n p).any (fun t => decide (Works w n t))

theorem baseOdd : ∀ n : Fin 10, 0 < n.val → ∀ a b c d : Bool,
    found (ow a b c d) n.val false = true := by
  decide +kernel

theorem baseEven : ∀ n : Fin 10, 0 < n.val → ∀ a b c d e : Bool,
    found (ew a b c d e) n.val true = true := by
  decide +kernel

theorem baseLift {w : Stream} {p : Bool} (small : n < 10)
    (hw : ∀ i, i<9 → w i = pd (l+i)) (ok : found w n p = true) :
    ∃ a b c, Shared l (l+n) a b c := by
  unfold found at ok
  obtain ⟨⟨a,b,c⟩, _, he⟩ := List.any_eq_true.mp ok
  have work := of_decide_eq_true he
  change Works w n (a,b,c) at work
  obtain ⟨bounds, cover⟩ := work
  refine ⟨l+a,l+b,l+c,by omega,?_⟩
  intro i k il kp ir
  obtain ⟨j,hj,h₁,h₂,hs,hh⟩ := cover ⟨i-l,by omega⟩ ⟨k,by omega⟩ kp (by change i-l+k ≤ n; omega)
  simp only at hj h₁ h₂ hs hh
  refine ⟨l+j.val, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro t ht
    have e := hs ⟨t,ht⟩
    simp only at e
    rw [hw _ (by omega), hw _ (by omega), show l+(i-l+t) = i+t by omega,
        show l+(j.val+t) = l+j.val+t by omega] at e
    exact e
  · unfold Hit at *
    omega

theorem small (l n : Nat) (pos : 0<n) (sn : n<10) :
    ∃ a b c, Shared l (l+n) a b c := by
  by_cases evenL : l%2=0
  · apply baseLift sn _ (baseOdd ⟨n,sn⟩ pos (pd (l+1)) (pd (l+3)) (pd (l+5)) (pd (l+7)))
    intro i hi
    have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact (zero (by omega)).symm
  · apply baseLift sn _ (baseEven ⟨n,sn⟩ pos (pd l) (pd (l+2)) (pd (l+4)) (pd (l+6)) (pd (l+8)))
    intro i hi
    have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact (zero (by omega)).symm

theorem sharedThree (l n : Nat) (pos : 0<n) :
    ∃ a b c, Shared l (l+n) a b c := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases sn : n<10
    · exact small l n pos sn
    obtain ⟨a,b,c,h⟩ := ih ((l+n)/2-l/2) (by omega) (l/2) (by omega)
    rw [show l/2+((l+n)/2-l/2) = (l+n)/2 by omega] at h
    exact ⟨_,_,_,liftShared (by omega) h⟩

def shift (l : Nat) : Stream := fun i => pd (l+i)

/-- Any nonempty factor has an attractor with at most three distinct marks. -/
theorem three (l n : Nat) (pos : 0<n) :
    ∃ marks, Attractor (shift l) n marks ∧ marks.length = 3 := by
  obtain ⟨a,b,c,bounds,h⟩ := sharedThree l n pos
  refine ⟨[a-l,b-l,c-l], ⟨?_,?_⟩,rfl⟩
  · intro z hz
    simp at hz
    omega
  · intro i k kp ir
    obtain ⟨j,jl,jr,_,_,hs,hit⟩ := h (l+i) k (by omega) kp (by omega)
    refine ⟨j-l,by omega,?_,?_⟩
    · intro t ht
      unfold shift
      rw [show l+(i+t)=l+i+t by omega,show l+(j-l+t)=j+t by omega]
      exact hs t ht
    · unfold Hit at *
      rcases hit with e|e|e
      · exact ⟨a-l,by simp,by omega⟩
      · exact ⟨b-l,by simp,by omega⟩
      · exact ⟨c-l,by simp,by omega⟩

-- Three factors with disjoint occurrence supports certify sharpness.
def Confined (i k lo hi : Nat) : Prop :=
  ∀ t : Fin 18, t.val+k ≤ 17 →
    (∀ j : Fin k, shift 47 (i+j.val) = shift 47 (t.val+j.val)) →
    lo ≤ t.val ∧ t.val+k ≤ hi

instance (i k lo hi : Nat) : Decidable (Confined i k lo hi) := by
  unfold Confined; infer_instance

theorem separation :
    Confined 0 6 0 6 ∧ Confined 6 3 6 11 ∧ Confined 11 6 11 17 := by
  decide +kernel

theorem mustHit {i k lo hi : Nat} {marks : List Nat}
    (h : Attractor (shift 47) 17 marks)
    (ck : Confined i k lo hi) (pos : 0<k) (bound : i+k ≤ 17) :
    ∃ z ∈ marks, lo < z ∧ z ≤ hi := by
  obtain ⟨t,ht,hs,z,hz,hit⟩ := h.2 i k pos bound
  have g : lo ≤ t ∧ t+k ≤ hi :=
    ck ⟨t,by omega⟩ ht (fun j => hs j.val j.isLt)
  unfold Hit at hit
  exact ⟨z,hz,by omega⟩

theorem sharp : Minimum (shift 47) 17 3 := by
  refine ⟨three _ _ (by decide), ?_⟩
  intro marks h
  obtain ⟨f,g,j⟩ := separation
  obtain ⟨x,hx,bx⟩ := mustHit h f (by decide) (by decide)
  obtain ⟨y,hy,byy⟩ := mustHit h g (by decide) (by decide)
  obtain ⟨z,hz,bz⟩ := mustHit h j (by decide) (by decide)
  match marks with
  | [] => simp at hx
  | [_] => simp at hx hy; omega
  | [_,_] => simp at hx hy hz; omega
  | _::_::_::_ => simp

#print axioms sharedThree
#print axioms three
#print axioms sharp
end PeriodDoubling.Factors
