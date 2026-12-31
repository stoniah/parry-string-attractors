import PeriodDoubling.Factors

/-! Pair projection with independent end deletions on arbitrary intervals.
    Offsets start at zero. Marks in (l,r] have one-based absolute positions. -/
namespace PeriodDoubling.Projection
open Parry
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {l r i k a b : Nat} {A B : Prop}

def Pair (l r : Nat) (A B : Prop) (a b : Nat) : Prop :=
  ∀ i k, l ≤ i → 0 < k → i+k ≤ r →
    ∃ t, l ≤ t ∧ t+k ≤ r ∧ (A → l<i → l<t) ∧ (B → i+k<r → t+k<r) ∧
      Same pd i t k ∧ (Hit t k a ∨ Hit t k b)

theorem swapPair (h : Pair l r A B a b) : Pair l r A B b a := by
  intro i k hi hk he
  obtain ⟨t, tl, tr, x, y, hs, hit⟩ := h i k hi hk he
  exact ⟨t, tl, tr, x, y, hs, hit.symm⟩

-- Away from the last position in each dyadic block all letters are fixed.
theorem congrPD {u v : Nat} (e : u%16 = v%16) (ne : u%16 ≠ 15) :
    pd u = pd v := by
  rw [pd_eq u, pd_eq v]
  by_cases h : u%2=0
  · rw [if_pos h, if_pos (by omega)]
  rw [if_neg h, if_neg (by omega), pd_eq (u/2), pd_eq (v/2)]
  by_cases h' : u/2%2=0
  · rw [if_pos h', if_pos (by omega)]
  rw [if_neg h', if_neg (by omega), pd_eq (u/2/2), pd_eq (v/2/2)]
  by_cases h'' : u/2/2%2=0
  · rw [if_pos h'', if_pos (by omega)]
  rw [if_neg h'', if_neg (by omega), zero (i := u/2/2/2) (by omega),
    zero (i := v/2/2/2) (by omega)]

theorem border (x : Nat) (h : x%32=15) : pd x = false := by
  rw [pd_eq x, if_neg (by omega), pd_eq (x/2), if_neg (by omega),
      pd_eq (x/2/2), if_neg (by omega), pd_eq (x/2/2/2), if_neg (by omega),
      zero (i := x/2/2/2/2) (by omega)]
  rfl

-- The only missing length-five test at a 15-letter prefix is 00100.
-- It ends or begins at offset 15 modulo 32.
theorem missing (len : l+32 ≤ r) : ∃ t, l ≤ t ∧ t+5 ≤ r ∧ Same pd 11 t 5 := by
  let x := 32*((l+16)/32)+15
  have hx : x%32 = 15 := by unfold x; omega
  have h : l ≤ x ∧ x+1 ≤ l+32 := by unfold x; omega
  by_cases e : l+4 ≤ x
  · refine ⟨x-4,by omega,by omega,?_⟩
    intro j hj
    by_cases q : j=4
    · rw [q, show x-4+4=x by omega, border x hx]
      rfl
    exact congrPD (by omega) (by omega)
  · refine ⟨x,by omega,by omega,?_⟩
    intro j hj
    have q : pd (11+j) = pd (15+j) := by
      have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [q]
    by_cases z : j=0
    · rw [z, Nat.add_zero, Nat.add_zero, border x hx]
      rfl
    exact congrPD (by omega) (by omega)

theorem tests (len : l+32 ≤ r) (hk : k≤5) (endp : i+k≤16) :
    ∃ t, l ≤ t ∧ t+k ≤ r ∧ Same pd i t k := by
  by_cases h : i+k ≤ 15
  · let t := 16*((l+15)/16)
    have ht : l ≤ t ∧ t ≤ l+15 ∧ t%16=0 := by unfold t; omega
    refine ⟨t+i,by omega,by omega,?_⟩
    intro j hj
    exact congrPD (by omega) (by omega)
  obtain ⟨t, hl, hr, hs⟩ := missing len
  exact ⟨t+(i-11),by omega,by omega,hs.inside (by omega) (by omega) (by omega)⟩

theorem localPair (len : l+32 ≤ r) (h : Pair l r A B a b) : Local (win a) (win b) := by
  intro i k hp hi
  obtain ⟨u, ul, ur, hu⟩ := tests len (show k.val≤5 by omega) hi
  obtain ⟨t, _, _, _, _, hs, hit⟩ := h u k.val ul hp ur
  exact hit.imp (fun e => seen (hu.trans hs) e (by omega))
                (fun e => seen (hu.trans hs) e (by omega))

theorem parity (len : l+32 ≤ r) (h : Pair l r A B a b) : a%2=0 := by
  apply Classical.byContradiction
  intro ha
  have hb : b%2=0 := by
    obtain ⟨u, ulo, uhi, val⟩ := Factors.oneInFour l
    obtain ⟨t, _, _, _, _, hs, hit⟩ := h u 1 ulo (by omega) (by omega)
    have ht := hs 0 (by omega)
    simp only [Nat.add_zero, val] at ht
    have hu : t%2 ≠ 0 := by intro z; rw [zero z] at ht; contradiction
    unfold Hit at hit
    omega
  apply finiteLocal (win a 1) (win a 3) (win a 5) (win a 7)
    (win b 0) (win b 2) (win b 4) (win b 6) (win b 8)
  apply locChange (localPair len h)
  all_goals
    intro i hi
    have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact (windowZero (by omega)).symm


theorem liftPair (len : l+32 ≤ r)
    (h : Pair (l/2) (r/2) (A ∨ l%2=1) (B ∨ r%2=0) a b) :
    Pair l r A B (2*a) (2*b) := by
  intro i k il kp ir
  by_cases e : (i+k)/2=i/2
  · -- The singleton zero projects to the empty word. Use a marked
    -- parent one with enough room on each side.
    have hk : k=1 := by omega
    obtain ⟨u, ulo, uhi, val⟩ := Factors.oneInFour (l/2+1)
    obtain ⟨j, jl, jr, left, right, hs, hit⟩ := h u 1 (by omega) (by omega) (by omega)
    have v := hs 0 (by omega)
    simp only [Nat.add_zero, val] at v
    refine ⟨2*j+1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro ha _
      have := left (.inl ha) (by omega)
      omega
    · intro hb _
      have := right (.inl hb) (by omega)
      omega
    · intro t ht
      rw [show t=0 by omega, Nat.add_zero, Nat.add_zero, odd, ← v, zero (by omega)]
      rfl
    · unfold Hit at *
      omega
  obtain ⟨j, jl, jr, left, right, hs, hit⟩ :=
    h (i/2) ((i+k)/2-i/2) (by omega) (by omega) (by omega)
  refine ⟨2*j+i%2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases lo : l%2=1 ∧ l/2 < i/2
    · have := left (.inr lo.1) lo.2
      omega
    omega
  · by_cases hi : r%2=0 ∧ (i+k)/2 < r/2
    · have := right (.inr hi.1) (by omega)
      omega
    omega
  · intro ha _
    have := left (.inl ha)
    omega
  · intro hb _
    have := right (.inl hb)
    omega
  · intro t ht
    by_cases par : (i+t)%2 = 0
    · exact (zero par).trans (zero (by omega)).symm
    · have u := hs ((i+t)/2-i/2) (by omega)
      rw [show i+t=2*(i/2+((i+t)/2-i/2))+1 by omega,
          show 2*j+i%2+t=2*(j+((i+t)/2-i/2))+1 by omega, odd, odd, u]
  · unfold Hit at *
    omega


-- Move the singleton one strictly inside the parent so that its lift is 000.
theorem prepare (len : l+32 ≤ r) (lo : l/2 ≤ i) (kp : 0 < k) (hi : i+k ≤ r/2) :
    ∃ j, l/2 ≤ j ∧ j+k ≤ r/2 ∧ (l/2<i → l/2<j) ∧ (i+k<r/2 → j+k<r/2) ∧
      Same pd i j k ∧ ((∃ z, z < k ∧ pd (j+z) = false) ∨
        (k=1 ∧ pd j = true ∧ l/2<j ∧ j+k<r/2)) := by
  cases e : pd i with
  | false =>
    exact ⟨i, lo, hi, id, id, Same.refl pd i k, .inl ⟨0,kp,by simpa using e⟩⟩
  | true =>
    by_cases q : k=1
    · obtain ⟨u, ulo, uhi, val⟩ := Factors.oneInFour (l/2+1)
      refine ⟨u,by omega,by omega,by omega,by omega,?_,.inr ⟨q,val,by omega,by omega⟩⟩
      intro z hz
      rw [show z=0 by omega, Nat.add_zero, Nat.add_zero, e, val]
    exact ⟨i,lo,hi,id,id,Same.refl pd i k,.inl ⟨1,by omega,no11 i e⟩⟩

theorem phase {s t m : Nat} (hs : Same pd s t m)
    (test : (∃ z, z<m ∧ pd (s+z)=true) ∨
            (m=3 ∧ s%2=0 ∧ pd s=false ∧ pd (s+2)=false)) :
    t%2=s%2 := by
  rcases test with ⟨z,hz,h⟩ | ⟨q,e,f,g⟩
  · have u := hs z hz
    apply Classical.byContradiction
    intro v
    by_cases p : (s+z)%2=0
    · rw [zero p] at h; contradiction
    rw [zero (i := t+z) (by omega), h] at u
    contradiction
  · rw [e]
    have x := hs 0 (by omega)
    simp only [Nat.add_zero, f] at x
    have y := hs 2 (by omega)
    rw [g] at y
    apply Classical.byContradiction
    intro ne
    rw [show t = 2*(t/2)+1 by omega, odd] at x
    rw [show t+2 = 2*(t/2+1)+1 by omega, odd] at y
    simp at x y
    rw [no11 _ x] at y
    contradiction

theorem projectPair (len : l+32 ≤ r) (h : Pair l r A B (2*a) (2*b)) :
    Pair (l/2) (r/2) (A ∨ l%2=1) (B ∨ r%2=0) a b := by
  intro i k lo kp hi
  obtain ⟨j,jl,jr,jL,jR,hij,test⟩ := prepare len lo kp hi
  -- Pad on each side on which this occurrence avoids an endpoint.
  let s := if l/2<j then 2*j else 2*j+1
  let v := if j+k<r/2 then 2*(j+k)+1 else 2*(j+k)
  have sl : l ≤ s ∧ s/2=j ∧ (l/2<j → s=2*j) := by
    unfold s; split <;> omega
  have vr : v ≤ r ∧ v/2=j+k ∧ (j+k<r/2 → v=2*(j+k)+1) := by
    unfold v; split <;> omega
  obtain ⟨t, tl, tr, avoidL, avoidR, hs, hit⟩ := h s (v-s) sl.1 (by omega) (by omega)
  have ph : t%2=s%2 := by
    apply phase hs
    rcases test with ⟨z,hz,hz'⟩ | ⟨eq,_,x,y⟩
    · left
      refine ⟨2*(j+z)+1-s,by omega,?_⟩
      rw [show s + (2*(j+z)+1-s)=2*(j+z)+1 by omega, odd, hz']
      rfl
    · right
      have := sl.2.2 x
      have := vr.2.2 y
      exact ⟨by omega,by omega,zero (by omega),zero (by omega)⟩
  clear test
  refine ⟨t/2, by omega, by omega, ?_, ?_, hij.trans ?_, ?_⟩
  · intro flag z
    have hsl := sl.2.2 (jL z)
    rcases flag with ha|ha
    · have hav := avoidL ha (by omega)
      omega
    omega
  · intro flag z
    have hvr := vr.2.2 (jR z)
    rcases flag with hb|hb
    · have hav := avoidR hb (by omega)
      omega
    omega
  · intro z hz
    have e := hs (2*(j+z)+1-s) (by omega)
    rw [show s+(2*(j+z)+1-s)=2*(j+z)+1 by omega,
        show t+(2*(j+z)+1-s)=2*(t/2+z)+1 by omega, odd, odd] at e
    simpa using e
  · unfold Hit at *
    omega

/-- Exact projection of shared pairs. Flags permit deletion at the specified ends. -/
theorem recurrence (len : l+32 ≤ r) :
    Pair l r A B a b ↔ a%2=0 ∧ b%2=0 ∧
      Pair (l/2) (r/2) (A ∨ l%2=1) (B ∨ r%2=0) (a/2) (b/2) := by
  have da : a%2=0 → 2*(a/2)=a := by omega
  have db : b%2=0 → 2*(b/2)=b := by omega
  constructor
  · intro h
    have ha := parity len h
    have hb := parity len (swapPair h)
    refine ⟨ha,hb,projectPair len ?_⟩
    rwa [da ha,db hb]
  · rintro ⟨ha,hb,h⟩
    have g := liftPair len h
    rwa [da ha,db hb] at g


/-- Test the same absolute marks on every allowed trimmed interval.
    Marks outside a trimmed interval cannot hit its occurrences. -/
def AllTrims (l r : Nat) (A B : Prop) (a b : Nat) : Prop :=
  ∀ x y, (x = l ∨ A ∧ x = l+1) → (y = r ∨ B ∧ y+1 = r) →
  ∀ i k, x ≤ i → 0 < k → i+k ≤ y →
    ∃ t, x ≤ t ∧ t+k ≤ y ∧ Same pd i t k ∧ (Hit t k a ∨ Hit t k b)

theorem trims : Pair l r A B a b ↔ AllTrims l r A B a b := by
  constructor
  · intro h x y hx hy i k xi kp iy
    obtain ⟨t, tl, tr, u, v, hs, hit⟩ := h i k (by omega) kp (by omega)
    refine ⟨t,?_,?_,hs,hit⟩
    · rcases hx with e|⟨ha,e⟩
      · omega
      have := u ha (by omega)
      omega
    · rcases hy with e|⟨hb,e⟩
      · omega
      have := v hb (by omega)
      omega
  · intro h i k il kp ir
    classical
    let x := if A ∧ l<i then l+1 else l
    let y := if B ∧ i+k<r then r-1 else r
    have hx : x = l ∨ A ∧ x = l+1 := by unfold x; split <;> simp_all
    have hy : y = r ∨ B ∧ y+1 = r := by
      unfold y; split
      · rename_i e; exact .inr ⟨e.1,by omega⟩
      exact .inl rfl
    have xi : x ≤ i := by unfold x; split <;> omega
    have iy : i+k ≤ y := by unfold y; split <;> omega
    obtain ⟨t, tx, ty, hs, hit⟩ := h x y hx hy i k xi kp iy
    refine ⟨t,by omega,by omega,?_,?_,hs,hit⟩
    · intro ha e
      rw [show x=l+1 by exact if_pos ⟨ha,e⟩] at tx
      omega
    · intro hb e
      rw [show y=r-1 by exact if_pos ⟨hb,e⟩] at ty
      omega

theorem halving (len : l+32 ≤ r) :
    AllTrims l r A B a b ↔ a%2=0 ∧ b%2=0 ∧
      AllTrims (l/2) (r/2) (A ∨ l%2=1) (B ∨ r%2=0) (a/2) (b/2) := by
  rw [← trims, ← trims, recurrence len]

#print axioms halving
end PeriodDoubling.Projection
