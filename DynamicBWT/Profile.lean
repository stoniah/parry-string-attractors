import Std

/-! The two multiset descriptions of adjacent LCPs are hypotheses.
The proof of those descriptions by LF and the update algorithm are in README.md. -/
namespace DynamicBWT

def tail (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if t ≤ x then 1 else 0) + tail t xs

def caps (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => min t (x+1) + caps t xs

theorem tail_append (t : Nat) (xs ys : List Nat) :
    tail t (xs ++ ys) = tail t xs + tail t ys := by
  induction xs with
  | nil => simp [tail]
  | cons x xs ih => simp [tail, ih, Nat.add_assoc]

theorem tail_perm (t : Nat) {xs ys : List Nat} (perm : xs.Perm ys) :
    tail t xs = tail t ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp [tail, ih]
  | swap x y xs => simp only [tail]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem tail_step (t : Nat) (xs : List Nat) :
    tail (t+1) (xs.map Nat.succ) = tail t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tail, ih]

theorem tail_zeros (t z : Nat) :
    tail (t+1) (List.replicate z 0) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, tail, ih]

theorem tail_initial (xs : List Nat) : tail 0 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tail, ih, Nat.add_comm]

theorem caps_initial (xs : List Nat) : caps 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [caps, ih]

theorem caps_step (t : Nat) (xs : List Nat) :
    caps (t+1) xs = caps t xs + tail t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [caps, tail, ih]
    split <;> omega

-- a = all adjacent depths, b = boundaries, c = equal adjacencies,
-- g = gaps. Omitting zero depths after LF would lose the base case.
theorem telescoping (a b c g : List Nat) (z : Nat)
    (adj : a.Perm (b ++ c))
    (lf : a.Perm (List.replicate z 0 ++ (c ++ g).map Nat.succ)) (k : Nat) :
    tail k a + caps k b = a.length + caps k g := by
  induction k with
  | zero => simp [tail_initial, caps_initial]
  | succ k ih =>
    have e := tail_perm k adj
    rw [tail_append] at e
    rw [tail_perm (k+1) lf, tail_append, tail_zeros, tail_step, tail_append,
        caps_step, caps_step]
    omega

-- Apply d_k + k + tail k a = |a| + 1 in the valid length range.
theorem profile (a b c g : List Nat) (z k d : Nat)
    (adj : a.Perm (b ++ c))
    (lf : a.Perm (List.replicate z 0 ++ (c ++ g).map Nat.succ))
    (distinct : d + k + tail k a = a.length+1) :
    d + k + caps k g = 1 + caps k b := by
  have := telescoping a b c g z adj lf k
  omega

-- Discrete slope search: once the left envelope wins at a slope,
-- every right candidate loses strictly at the next integer slope.
theorem bridge (a b z i j : Int) (sep : i < j)
    (wins : b - z*j ≤ a - z*i) :
    b - (z+1)*j < a - (z+1)*i := by
  simp only [Int.add_mul, Int.one_mul]
  omega

-- Binary staircase for all interior k in the interval of the hand proof.
def loss (h k : Nat) : Int := 2 - (k : Int) + ((3*h-k+1)/2 : Nat)

theorem staircase (h k : Nat) (hl : h+4 ≤ k) (hr : k < 3*h) :
    loss h (k-1) + loss h (k+1) - 2*loss h k = 1 ∨
    loss h (k-1) + loss h (k+1) - 2*loss h k = -1 := by
  unfold loss
  omega

#print axioms telescoping
#print axioms profile
#print axioms bridge
#print axioms staircase
end DynamicBWT
