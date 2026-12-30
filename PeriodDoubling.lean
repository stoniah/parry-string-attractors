import TwoMarks

/-! Period-doubling prefixes. Offsets are zero based, marks are one based. -/
namespace PeriodDoubling
open Parry
set_option autoImplicit false
set_option maxHeartbeats 3000000

-- Structural recursion with a bound lets the kernel evaluate the short
-- prefixes. The equations even and odd identify the substitution fixed point.
def readPD : Nat → Nat → Bool
  | 0, _ => false
  | k+1, i => if i%2=0 then false else !readPD k (i/2)

def pd (i : Nat) := readPD (i+1) i

theorem enough (k i : Nat) (h : i≤k) : readPD (k+1) i = pd i := by
  induction i using Nat.strongRecOn generalizing k with
  | ind i ih =>
    unfold pd
    simp only [readPD]
    split
    · rfl
    · cases k with
      | zero => omega
      | succ k =>
        rw [ih _ (by omega) k (by omega)]
        cases i with
        | zero => omega
        | succ i =>
          rw [ih _ (by omega) i (by omega)]

theorem pd_eq (i : Nat) : pd i = if i%2=0 then false else !pd (i/2) := by
  unfold pd
  rw [readPD]
  split
  · rfl
  · cases i with
    | zero => omega
    | succ i => exact congrArg Bool.not (enough i _ (by omega))

theorem even (i : Nat) : pd (2*i) = false := by
  rw [pd_eq, if_pos (by omega)]

theorem odd (i : Nat) : pd (2*i+1) = !pd i := by
  rw [pd_eq, if_neg (by omega), show (2*i+1)/2=i by omega]

theorem zero {i : Nat} (h : i%2 = 0) : pd i = false := by
  rw [pd_eq, if_pos h]

variable {n a b m : Nat}

theorem swap (h : Covers pd n a b) : Covers pd n b a := by
  intro r k hp hr
  obtain ⟨t, h₁, h₂, h₃⟩ := h r k hp hr
  exact ⟨t, h₁, h₂, h₃.symm⟩

-- A nine-bit neighborhood, with irrelevant padding on the left.
def win (a d : Nat) := pd (a+d-5)

def Seen (w : Stream) (r k : Nat) :=
  ∃ i : Fin k, ∀ j : Fin k, w (4-i.val+j.val) = pd (r+j.val)

def Local (x y : Stream) : Prop :=
  ∀ r : Fin 16, ∀ k : Fin 6, 0 < k.val → r.val + k.val ≤ 16 →
    Seen x r.val k.val ∨ Seen y r.val k.val

theorem seen {t k r : Nat} (h : Same pd r t k) (p : Hit t k a) (l : k ≤ 5) :
    Seen (win a) r k := by
  unfold Hit at p
  refine ⟨⟨a-t-1, by omega⟩, ?_⟩
  intro j
  change pd (a+(4-(a-t-1)+j.val)-5) = _
  rw [show a+(4-(a-t-1)+j.val)-5=t+j.val by omega]
  exact (h _ j.isLt).symm

theorem localOf (hn : 16 ≤ n) (h : Covers pd n a b) : Local (win a) (win b) := by
  intro r k hp hl
  obtain ⟨t, _, hs, hit⟩ := h r.val k.val hp (by omega)
  exact hit.imp (fun e => seen hs e (by omega)) (fun e => seen hs e (by omega))

def ow (a b c d : Bool) : Stream
  | 1 => a | 3 => b | 5 => c | 7 => d | _ => false

def ew (a b c d e : Bool) : Stream
  | 0 => a | 2 => b | 4 => c | 6 => d | 8 => e | _ => false

instance (w : Stream) (r k : Nat) : Decidable (Seen w r k) := by unfold Seen; apply decidable_of_iff _ Classical.not_forall_not
instance (x y : Stream) : Decidable (Local x y) := by unfold Local; infer_instance

-- An odd mark and an even mark cannot together cover even the factors
-- of length at most five in the first sixteen letters. All 512 assignments
-- of the two padded neighborhoods are checked by kernel reduction.
theorem finiteLocal : ∀ a b c d e f g h i : Bool, ¬ Local (ow a b c d) (ew e f g h i) := by
  decide +kernel

theorem locChange {x y u v : Stream} (h : Local x y)
    (hx : ∀ i, i ≤ 8 → u i = x i) (hy : ∀ i, i ≤ 8 → v i = y i) : Local u v := by
  intro r k hp hr
  rcases h r k hp hr with ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    exact ⟨i, fun j => (hx _ (by omega)).trans (hi j)⟩
  · right
    exact ⟨i, fun j => (hy _ (by omega)).trans (hi j)⟩

theorem windowZero {d : Nat} (h : (a+d)%2=1) : win a d = false :=
  zero (by omega)

theorem one : pd 1 = true := by
  rw [pd_eq, if_neg (by decide), zero (by decide)]
  rfl

theorem evenMark (hn : 16 ≤ n) (h : Covers pd n a b) : a%2=0 := by
  apply Classical.byContradiction
  intro ha
  have hb : b%2=0 := by
    obtain ⟨t, _, hs, hit⟩ := h 1 1 (by omega) (by omega)
    have ht := hs 0 (by omega)
    simp only [Nat.add_zero, one] at ht
    have hu : t%2 ≠ 0 := by intro z; rw [zero z] at ht; contradiction
    unfold Hit at hit
    omega
  apply finiteLocal (win a 1) (win a 3) (win a 5) (win a 7)
    (win b 0) (win b 2) (win b 4) (win b 6) (win b 8)
  apply locChange (localOf hn h)
  all_goals
    intro i hi
    have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact (windowZero (by omega)).symm

theorem no11 (r : Nat) (hr : pd r = true) : pd (r+1) = false := by
  have hc : r%2 ≠ 0 := by intro z; rw [zero z] at hr; contradiction
  exact zero (by omega)

-- Covering 000 forces a marked even zero with a trailing letter.
-- This handles the one-letter factor 1 in the shorter prefix.
theorem triple (hn : 5 ≤ n) (h : Covers pd n (2*a) (2*b)) :
    ∃ t, 2*t+3 ≤ n ∧ pd t = true ∧ (Hit t 1 a ∨ Hit t 1 b) := by
  obtain ⟨t, ht, hs, hit⟩ := h 2 3 (by omega) (by omega)
  have f := hs 0 (by omega)
  have g := hs 1 (by omega)
  have j := hs 2 (by omega)
  have h0 : pd 2 = false := zero (by decide)
  have h1 : pd 3 = false := by simpa [one] using odd 1
  have h2 : pd 4 = false := zero (by decide)
  change pd 2 = pd t at f
  change pd 3 = pd (t+1) at g
  change pd 4 = pd (t+2) at j
  rw [h0] at f
  rw [h1] at g
  rw [h2] at j
  have e : t%2=0 := by
    apply Classical.byContradiction
    intro ne
    rw [show t = 2*(t/2)+1 by omega, odd] at f
    rw [show t+2 = 2*(t/2+1)+1 by omega, odd] at j
    simp at f j
    rw [no11 _ f] at j
    contradiction
  rw [show t+1 = 2*(t/2)+1 by omega, odd] at g
  simp at g
  refine ⟨t/2, by omega, g, ?_⟩
  unfold Hit at *
  omega

-- d=1 requires room for a trailing zero, d=0 does not.
theorem down (hn : 5 ≤ n) (h : Covers pd n (2*a) (2*b)) {d : Nat} (hd : d ≤ 1) :
    Covers pd ((n-d)/2) a b := by
  intro r k hp hr
  by_cases single : k=1 ∧ pd r=true
  · obtain ⟨t, ht, hu, hit⟩ := triple hn h
    obtain ⟨rfl, e⟩ := single
    refine ⟨t, by omega, ?_, hit⟩
    intro j hj
    rw [show j=0 by omega, Nat.add_zero, Nat.add_zero, hu, e]
  have z : ∃ i, i<k ∧ pd (r+i) = false := by
    cases hc : pd r with
    | false => exact ⟨0, hp, hc⟩
    | true =>
      have ne : k ≠ 1 := fun e => single ⟨e, hc⟩
      exact ⟨1, by omega, no11 _ hc⟩
  obtain ⟨t, ht, hs, hit⟩ := h (2*r) (2*k+d) (by omega) (by omega)
  have e : t%2 = 0 := by
    obtain ⟨i, hi, hz⟩ := z
    have u := hs (2*i+1) (by omega)
    rw [show 2*r+(2*i+1)=2*(r+i)+1 by omega, odd, hz] at u
    apply Classical.byContradiction
    intro ne
    rw [zero (i := t+(2*i+1)) (by omega)] at u
    contradiction
  refine ⟨t/2, by omega, ?_, ?_⟩
  · intro j hj
    have u := hs (2*j+1) (by omega)
    rw [show 2*r+(2*j+1)=2*(r+j)+1 by omega,
        show t+(2*j+1)=2*(t/2+j)+1 by omega, odd, odd] at u
    simpa using u
  · unfold Hit at *
    omega

-- Project onto the even positions, then lift with the same end parities.
theorem up (hn : 5 ≤ n) (h : Covers pd (n/2) a b)
    (g : Covers pd ((n-1)/2) a b) : Covers pd n (2*a) (2*b) := by
  intro r k hp hr
  by_cases noEven : (r+k)/2 = r/2
  · have hk : k=1 := by omega
    obtain ⟨t, ht, hs, hit⟩ := h 1 1 (by omega) (by omega)
    have u := hs 0 (by omega)
    simp only [Nat.add_zero, one] at u
    refine ⟨2*t+1, by omega, ?_, ?_⟩
    · intro i hi
      rw [show i=0 by omega, Nat.add_zero, Nat.add_zero, odd, ← u, zero (by omega)]
      rfl
    · unfold Hit at *
      omega
  have sm : Covers pd ((n-(r+k)%2)/2) a b := by
    rcases (show (r+k)%2=0 ∨ (r+k)%2=1 by omega) with e|e
    · rw [e]; exact h
    · rw [e]; exact g
  obtain ⟨t, ht, hs, hit⟩ :=
    sm (r/2) ((r+k)/2-r/2) (by omega) (by omega)
  refine ⟨2*t+r%2, by omega, ?_, ?_⟩
  · intro j hj
    by_cases par : (r+j)%2=0
    · exact (zero par).trans (zero (by omega)).symm
    · have u := hs ((r+j)/2-r/2) (by omega)
      rw [show r+j=2*(r/2+((r+j)/2-r/2))+1 by omega,
          show 2*t+r%2+j=2*(t+((r+j)/2-r/2))+1 by omega, odd, odd, u]
  · unfold Hit at *
    omega

theorem recurrence (hn : 16 ≤ n) :
    Covers pd n a b ↔ a%2=0 ∧ b%2=0 ∧ Covers pd (n/2) (a/2) (b/2) ∧
      Covers pd ((n-1)/2) (a/2) (b/2) := by
  have hal : a%2=0 → 2*(a/2)=a := by omega
  have hbl : b%2=0 → 2*(b/2)=b := by omega
  constructor
  · intro h
    have e := evenMark hn h
    have f := evenMark hn (swap h)
    have hh : Covers pd n (2*(a/2)) (2*(b/2)) := by rwa [hal e,hbl f]
    exact ⟨e, f, down (by omega) hh (d:=0) (by decide), down (by omega) hh (d:=1) (by decide)⟩
  · rintro ⟨e,f,h,g⟩
    have hh := up (n:=n) (by omega) h g
    rwa [hal e,hbl f] at hh

-- Both endpoints are compared with 2*(n+1). Doubling the two marks
-- doubles both endpoints. Every row below has at least one odd coordinate.
def seed : Nat → Nat → Option (Nat × Nat)
  | 3, 6 => some (14,24)
  | 2, 3 => some (8,12)
  | 1, 2 => some (5,8)
  | 2, 5 => some (12,16)
  | 5, 10 => some (26,32)
  | 6, 11 => some (28,32)
  | _, _ => none

def readWindow : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | k+1, a, b =>
    if 0<a ∧ a%2=0 ∧ b%2=0 then
      (readWindow k (a/2) (b/2)).map (fun p => (2*p.1, 2*p.2))
    else seed a b

def window (a b : Nat) := readWindow (a+1) a b

theorem enoughWindow (k a b : Nat) (h : a≤k) : readWindow (k+1) a b = window a b := by
  induction a using Nat.strongRecOn generalizing k b with
  | ind a ih =>
    unfold window
    simp only [readWindow]
    split
    · cases k with
      | zero => omega
      | succ k =>
        rw [ih _ (by omega) k _ (by omega)]
        cases a with
        | zero => omega
        | succ a =>
          rw [ih _ (by omega) a _ (by omega)]
    · rfl

theorem window_eq (a b : Nat) : window a b =
    if 0<a ∧ a%2=0 ∧ b%2=0 then
      (window (a/2) (b/2)).map (fun p => (2*p.1, 2*p.2))
    else seed a b := by
  unfold window
  rw [readWindow]
  split
  · cases a with
    | zero => omega
    | succ a => rw [enoughWindow a _ _ (by omega)]; rfl
  · rfl

def fits (n : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (l,u) => decide (l ≤ 2*(n+1) ∧ 2*(n+1) ≤ u)

def matchesPair (n a b : Nat) := fits n (window a b) = true

theorem limits {l u : Nat} (h : window a b = some (l,u)) :
    0<a ∧ a<b ∧ 2*b<l ∧ u%2=0 ∧ (l%2=0 ∨ u≤8) := by
  induction a using Nat.strongRecOn generalizing b l u with
  | ind a ih =>
    rw [window_eq] at h
    split at h
    · cases e : window (a/2) (b/2) with
      | none => simp [e] at h
      | some p =>
        rcases p with ⟨v,w⟩
        have h₁ := ih (a/2) (by omega) e
        simp [e] at h
        omega
    · unfold seed at h
      split at h <;> simp at h <;> omega

theorem matchRec (hn : 16 ≤ n) (ha : 0 < a) :
    matchesPair n a b ↔ a%2=0 ∧ b%2=0 ∧ matchesPair (n/2) (a/2) (b/2) ∧
      matchesPair ((n-1)/2) (a/2) (b/2) := by
  unfold matchesPair
  rw [window_eq]
  split
  · cases e : window (a/2) (b/2) with
    | none => simp [fits]
    | some p =>
      rcases p with ⟨l,u⟩
      have hh := limits e
      change fits n (some (2*l,2*u)) = true ↔ _
      simp only [fits, decide_eq_true_eq]
      omega
  · have h : fits n (seed a b) = false := by
      unfold seed
      split <;> simp [fits] <;> omega
    rw [h]
    simp
    omega

def SmallCover (n a b : Nat) :=
  ∀ r k : Fin 16, 0 < k.val → r.val+k.val ≤ n →
    ∃ t : Fin 16, t.val+k.val ≤ n ∧
      (∀ j : Fin k.val, pd (r.val+j.val) = pd (t.val+j.val)) ∧
      ((t.val < a ∧ a ≤ t.val+k.val) ∨ (t.val < b ∧ b ≤ t.val+k.val))

local instance decEx {k : Nat} (p : Fin k → Prop) [DecidablePred p] : Decidable (∃ i, p i) := by
  apply decidable_of_iff _ Classical.not_forall_not

instance (n a b : Nat) : Decidable (SmallCover n a b) := by
  unfold SmallCover
  infer_instance

instance (n a b : Nat) : Decidable (matchesPair n a b) := by
  unfold matchesPair
  infer_instance

-- Bounded quantifiers suffice for the base cases of strong induction.
theorem finiteBase :
    ∀ n a b : Fin 16, 2 ≤ n.val → 0 < a.val → a.val < b.val → b.val ≤ n.val →
      (SmallCover n.val a.val b.val ↔ matchesPair n.val a.val b.val) := by
  decide +kernel

theorem smallIff (hn : n<16) : Covers pd n a b ↔ SmallCover n a b := by
  constructor
  · intro h r k hp hr
    obtain ⟨t, ht, hs, hit⟩ := h r.val k.val hp hr
    exact ⟨⟨t,by omega⟩, ht, fun j => hs j.val j.isLt, hit⟩
  · intro h r k hp hr
    obtain ⟨t, ht, hs, hit⟩ := h ⟨r,by omega⟩ ⟨k,by omega⟩ hp hr
    exact ⟨t.val, ht, fun j hj => hs ⟨j,hj⟩, hit⟩

theorem bounded (hn : 2 ≤ n) (hab : a<b) (h : Covers pd n a b) :
    0<a ∧ b≤n := by
  obtain ⟨s, hs, eu, hu⟩ := h 0 1 (by omega) (by omega)
  obtain ⟨t, ht, ev, hv⟩ := h 1 1 (by omega) (by omega)
  have st : s ≠ t := by
    intro eq
    subst s
    have e := (eu 0 (by omega)).trans (ev 0 (by omega)).symm
    change pd 0 = pd 1 at e
    rw [zero (by decide), one] at e
    contradiction
  unfold Hit at *
  omega

theorem allPairs (hn : 2 ≤ n) (hab : a<b) :
    Covers pd n a b ↔ matchesPair n a b := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    by_cases inRange : 0 < a ∧ b ≤ n
    · by_cases size : 16 ≤ n
      · rw [recurrence size, matchRec size inRange.1]
        by_cases evenBoth : a%2=0 ∧ b%2=0
        · have lt : a/2 < b/2 := by omega
          rw [ih (n/2) (by omega) (by omega) lt, ih ((n-1)/2) (by omega) (by omega) lt]
        · omega
      · rw [smallIff (by omega)]
        exact finiteBase ⟨n,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ hn inRange.1 hab inRange.2
    · constructor
      · exact fun h => False.elim (inRange (bounded hn hab h))
      · unfold matchesPair
        cases e : window a b with
        | none => simp [fits]
        | some z =>
          rcases z with ⟨l,u⟩
          have hh := limits e
          simp only [fits, decide_eq_true_eq]
          omega

/-- The six rows describe exactly the ordered pairs of marks of the prefix. -/
theorem characterize (hn : 2 ≤ n) (hab : a<b) :
    Attractor pd n [a,b] ↔ matchesPair n a b := by
  rw [← allPairs hn hab]
  constructor
  · intro h r k hp hr
    obtain ⟨t, ht, hs, z, hz, hit⟩ := h.2 r k hp hr
    simp at hz
    exact ⟨t, ht, hs, by rcases hz with rfl|rfl <;> simp [hit]⟩
  · intro h
    obtain ⟨ha,hb⟩ := bounded hn hab h
    refine ⟨?_, ?_⟩
    · intro z hz
      simp at hz
      omega
    · intro r k hp hr
      obtain ⟨t, ht, hs, hit⟩ := h r k hp hr
      refine ⟨t,ht,hs,?_⟩
      rcases hit with u|u
      · exact ⟨a,by simp,u⟩
      · exact ⟨b,by simp,u⟩

theorem doubled (ha : 0 < a) :
    window (2*a) (2*b) = (window a b).map (fun p => (2*p.1,2*p.2)) := by
  rw [window_eq, if_pos (by omega), show 2*a/2=a by omega, show 2*b/2=b by omega]

theorem scale (t : Nat) (ht : 8 ≤ t) :
    ∃ k, 0<k ∧ 8*k ≤ t ∧ t < 16*k ∧
      window (2*k) (3*k) = some (8*k,12*k) ∧
      window (2*k) (5*k) = some (12*k,16*k) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 16
    · refine ⟨1,by omega,by omega,by omega,?_,?_⟩ <;> rw [window_eq, if_neg (by decide)] <;> rfl
    obtain ⟨k,hk,h₁,h₂,h₃,h₄⟩ := ih (t/2) (by omega) (by omega)
    refine ⟨2*k,by omega,by omega,by omega,?_,?_⟩
    · rw [show 3*(2*k)=2*(3*k) by omega, doubled (by omega), h₃]
      rw [show 8*(2*k)=2*(8*k) by omega, show 12*(2*k)=2*(12*k) by omega]
      rfl
    · rw [show 5*(2*k)=2*(5*k) by omega, doubled (by omega), h₄]
      rw [show 12*(2*k)=2*(12*k) by omega, show 16*(2*k)=2*(16*k) by omega]
      rfl

theorem minimumTwo (hn : 2 ≤ n) : Minimum pd n 2 := by
  constructor
  · by_cases s : n=2
    · subst n
      refine ⟨[1,2],(characterize (by decide) (by decide)).mpr ?_,rfl⟩
      unfold matchesPair
      rw [window_eq, if_neg (by decide)]
      rfl
    obtain ⟨k,hk,hl,hr,p,q⟩ := scale (2*(n+1)) (by omega)
    by_cases low : 2*(n+1) ≤ 12*k
    · refine ⟨[2*k,3*k],(characterize hn (by omega)).mpr ?_,rfl⟩
      simp only [matchesPair,p,fits,decide_eq_true_eq]
      omega
    · refine ⟨[2*k,5*k],(characterize hn (by omega)).mpr ?_,rfl⟩
      simp only [matchesPair,q,fits,decide_eq_true_eq]
      omega
  · intro marks h
    obtain ⟨i,hi,e⟩ := letterWitness h 0 (by omega)
    obtain ⟨j,hj,f⟩ := letterWitness h 1 (by omega)
    rw [zero (by decide)] at e
    rw [one] at f
    cases marks with
    | nil => simp at hi
    | cons z zs =>
      cases zs with
      | nil =>
        simp only [List.mem_singleton] at hi hj
        rw [hi] at e
        rw [hj] at f
        exact Bool.noConfusion (e.trans f.symm)
      | cons w ws => simp

#print axioms recurrence
#print axioms characterize
#print axioms minimumTwo
end PeriodDoubling
