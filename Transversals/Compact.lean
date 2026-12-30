import Std

/-! Arithmetic of overlapping windows on chains of equal spacing.
    h counts gaps, so a window uses h+1 vertices. -/
namespace Transversals.Compact
set_option autoImplicit false

def windows (h : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (j-h) + windows h js

def chainsOf (h : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (if j = h then 1 else 0) + chainsOf h js

theorem secondDifference (h : Nat) (pos : 0 < h) (js : List Nat) :
    windows (h-1) js + windows (h+1) js =
      2 * windows h js + chainsOf h js := by
  induction js with
  | nil => simp [windows, chainsOf]
  | cons j js ih =>
    simp only [windows, chainsOf]
    split <;> omega

theorem flag (h : Nat) (pos : 0 < h) (js : List Nat) :
    2 * windows h js < windows (h-1) js + windows (h+1) js ↔ h ∈ js := by
  rw [secondDifference h pos js]
  suffices 0 < chainsOf h js ↔ h ∈ js by
    rw [← this]
    omega
  induction js with
  | nil => simp [chainsOf]
  | cons j js ih =>
    simp only [chainsOf, List.mem_cons, ← ih]
    split <;> omega

def total (h : Nat) (weight : Nat → Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (if h < j then weight j else 0) + total h weight js

theorem longChains (h : Nat) (js : List Nat) :
    windows h js = windows (h+1) js + total h (fun _ => 1) js := by
  induction js with
  | nil => simp [windows, total]
  | cons j js ih =>
    simp only [windows, total]
    split <;> omega

theorem covered (h : Nat) (pos : 0 < h) (js : List Nat) :
    total h (fun j => j-1) js = windows h js + (h-1)*total h (fun _ => 1) js ∧
    total h id js = total h (fun j => j-1) js + total h (fun _ => 1) js := by
  induction js with
  | nil => simp [total, windows]
  | cons j js ih =>
    simp only [total, windows, id_eq, Nat.mul_add]
    by_cases hj : h < j
    · simp only [hj, if_true, Nat.mul_one]
      omega
    · simp only [hj, if_false, Nat.mul_zero]
      omega

#print axioms secondDifference
#print axioms flag
#print axioms longChains
#print axioms covered
end Transversals.Compact
