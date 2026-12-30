import Std

/-! Local extension counts and the cost of aligning a group.
The reduction from suffixes to these hypotheses is a hand proof. -/
namespace BatchProfile

-- A slot at a branching depth is either a one or a zero.
-- A helper digit matching both prefixes has to be exactly v.
theorem helper (h i v : Nat) (hi : i < h) (hv : v < h)
    (left : 2*v ≤ 2*i) (right : 2*(h-1-v) ≤ 2*(h-1-i)) : i = v := by
  omega

-- The two offsets sum to 2*(h-1). The level spacing is 4*h.
theorem band (h s t d u v : Nat) (hh : 0 < h) (hu : u < h) (hv : v < h)
    (len : 4*h*(s+t)+2*u+2*(h-1-v) = 4*h*d+2*(h-1)) :
    s+t = d ∧ u = v := by
  have E : s+t = d := by
    rcases Nat.lt_trichotomy (s+t) d with e | e | e
    · have step := Nat.mul_le_mul_left (4*h) (show s+t+1 ≤ d from e)
      rw [Nat.mul_succ] at step
      omega
    · exact e
    · have step := Nat.mul_le_mul_left (4*h) (show d+1 ≤ s+t from e)
      rw [Nat.mul_succ] at step
      omega
  rw [E] at len
  exact ⟨E, by omega⟩

-- Start with the pair (1,1). The compatible edited record adds one
-- new pair iff a left or a right letter differs from the helper.
def order (b v a : Nat) : Int :=
  if b ≤ v ∧ v ≤ a then
    (if b < v ∨ v < a then 1 else 0) -
    (if v < a then 1 else 0) -
    (if b < v then 1 else 0)
  else 0

def loss (b v a : Nat) : Nat := if b < v ∧ v < a then 1 else 0

theorem contribution (b v a : Nat) : order b v a = -(loss b v a : Int) := by
  unfold order loss
  repeat' first | split
  all_goals omega

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h+1 => total f h + f h

theorem head (f : Nat → Nat) (h : Nat) :
    total f (h+1) = f 0 + total (fun i => f (i+1)) h := by
  induction h with
  | zero => simp [total]
  | succ h ih =>
    conv =>
      lhs
      rw [total, ih, Nat.add_assoc]
    conv =>
      rhs
      arg 2
      rw [total]

theorem middle (b a h : Nat) :
    total (fun v => loss b v a) h = min a h - (b+1) := by
  induction h with
  | zero => simp [total]
  | succ h ih =>
    rw [total, ih]
    unfold loss
    split <;> omega

def tri (a : Nat) := total (fun b => a-(b+1)) a

theorem clip (a h : Nat) (le : a ≤ h) :
    total (fun b => a-(b+1)) h = tri a := by
  induction h with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ h ih =>
    by_cases eq : a = h+1
    · subst a
      rfl
    · rw [total, ih (by omega)]
      omega

theorem triangle (a : Nat) : 2*tri a = a*(a-1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have step : tri (a+1) = a + tri a := by
      unfold tri
      rw [head]
      simp
    rw [step, Nat.mul_add, ih, Nat.add_sub_cancel, Nat.succ_mul a a]
    cases a with
    | zero => rfl
    | succ a =>
      rw [Nat.add_sub_cancel, Nat.mul_succ (a+1) a]
      omega

theorem interior (h : Nat) :
    6 * total (fun a => total (fun b => total (fun v => loss b v a) h) h) h =
    h*(h-1)*(h-2) := by
  have eq : ∀ t, t ≤ h →
      total (fun a => total (fun b => total (fun v => loss b v a) h) h) t =
      total tri t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      conv => rhs; rw [total]
      rw [total, ih (by omega)]
      have le : t ≤ h := by omega
      simp only [middle, Nat.min_eq_left le, clip _ _ le]
  rw [eq h (by omega)]
  clear eq
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [total, Nat.mul_add, ih, Nat.add_sub_cancel]
    have T := triangle h
    cases h with
    | zero => rfl
    | succ h =>
      cases h with
      | zero => rfl
      | succ h =>
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at T ⊢
        rw [Nat.mul_assoc (h+3), Nat.mul_comm (h+3), Nat.mul_add _ h 3]
        rw [Nat.mul_comm _ 3]
        omega

-- If all far anchors are kept, the number of excess modal letters
-- on one side of a gap never exceeds its number of near letters.
theorem excess (fixed old new : Nat) :
    (fixed+old) - min (fixed+old) (fixed+new) ≤ old := by omega

theorem choose (a b p q trimmed edges : Nat)
    (near : a = p+q) (minority : b = p+trimmed)
    (cover : min a b ≤ 2*edges) :
    p + min q trimmed ≤ 2*edges := by omega

#print axioms helper
#print axioms band
#print axioms contribution
#print axioms middle
#print axioms triangle
#print axioms interior
#print axioms excess
#print axioms choose
end BatchProfile
