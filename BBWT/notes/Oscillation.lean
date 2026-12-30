import Std

/-! Counting transitions in the 0110 block of oscillation.md.
The classification of the sorted rows is a hand proof. -/
namespace Oscillation

def cost : Nat → List Nat → Nat
  | _, [] => 0
  | a, b :: t => (if a = b then 0 else 1) + cost b t

def ones (p : Nat) (t : List Nat) := List.replicate p 1 ++ t

@[simp] theorem keep (p : Nat) (t : List Nat) :
    cost 1 (ones p t) = cost 1 t := by
  induction p with
  | zero => simp [ones]
  | succ p ih =>
    rw [show ones (p+1) t = 1 :: ones p t by simp [ones, List.replicate_succ]]
    simp [cost, ih]

@[simp] theorem enter (p : Nat) (t : List Nat) :
    cost 0 (ones (p+1) t) = 1 + cost 1 t := by
  rw [show ones (p+1) t = 1 :: ones p t by simp [ones, List.replicate_succ]]
  simp [cost]

def groups (high : Bool) (tail : List Nat) : Nat → List Nat
  | 0 => tail
  | p+1 =>
    let rest := ones p (groups high tail p)
    if high then ones p (0 :: 1 :: 0 :: rest)
    else ones (p+1) (0 :: 0 :: rest)

theorem internal (h : Nat) (t u : List Nat)
    (start : cost 1 t = cost 1 u) (last : cost 0 t = cost 0 u) :
    cost 1 (groups true t h) = cost 1 (groups false u h) + 2*h := by
  induction h with
  | zero => simp [groups, start]
  | succ p ih =>
    cases p with
    | zero => simp [groups, ones, cost, last] <;> omega
    | succ p =>
      rw [groups]
      conv =>
        rhs
        arg 1
        rw [groups]
      simp [cost] <;> omega

-- The two trailing 1-block lengths can be arbitrary positive integers.
-- This also compares m with m+1, and includes any following letters.
theorem drop (h r s : Nat) (tail : List Nat) :
    cost 1 (groups true (ones (r+1) (0 :: tail)) h) =
    cost 1 (groups false (ones (s+1) (0 :: tail)) h) + 2*h := by
  apply internal <;> simp

theorem variation (r h e : Nat) (small : e ≤ 2*h) :
    (r+e-r) + (r+2*h-(r+e)) + (r+2*h-r) = 4*h := by
  omega

theorem total (h : Nat) (hh : 2 ≤ h) :
    1+7+2*h+2+1+(2*h+1)+3+2+(2*h+1+2*((h-2)/2)) = 7*h+16-h%2 := by
  omega

#print axioms total
#print axioms drop
#print axioms variation
end Oscillation
