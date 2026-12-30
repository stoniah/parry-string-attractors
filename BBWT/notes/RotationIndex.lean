import Std

/-! The lifetime bound for the substring BBWT index.
    A record represents [left,right) present at cuts birth,...,left.
    The input list is in text order. The suffix factorization supplies
    the hypotheses that simultaneously active intervals fit in [t,n). -/
namespace BBWTLifetime

structure Record where
  birth : Nat
  left : Nat
  right : Nat

def Record.cost (x : Record) := min (x.right-x.left) (x.left+1-x.birth)
def Record.beginPay (x : Record) := x.left+1-x.cost
def Record.pays (x : Record) (t : Nat) :=
  if x.beginPay ≤ t ∧ t ≤ x.left then 1 else 0

def fit (t n : Nat) : Nat → List Record → Prop
  | lower, [] => lower ≤ n
  | lower, x :: xs =>
    if x.birth ≤ t ∧ t ≤ x.left then
      lower ≤ x.left ∧ x.left < x.right ∧ fit t n x.right xs
    else fit t n lower xs

def charges (t : Nat) : List Record → Nat
  | [] => 0
  | x :: xs => x.pays t + charges t xs

def cost : List Record → Nat
  | [] => 0
  | x :: xs => x.cost + cost xs

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total f j + f j

theorem packed (t n : Nat) (xs : List Record) (lower : Nat) (ht : t ≤ lower)
    (h : fit t n lower xs) :
    2 ^ charges t xs * (lower+1-t) ≤ n+1-t := by
  induction xs generalizing lower with
  | nil =>
    simp only [fit] at h
    simp only [charges, Nat.pow_zero, Nat.one_mul]
    omega
  | cons x xs ih =>
    simp only [fit] at h
    simp only [charges, Record.pays, Record.beginPay, Record.cost]
    split at h
    · obtain ⟨hl, hr, hfit⟩ := h
      have hp := ih x.right (by omega) hfit
      split
      · rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hp
      · rw [Nat.zero_add]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hp
    · split
      · omega
      · rw [Nat.zero_add]
        exact ih lower ht h

theorem perCut (t n : Nat) (xs : List Record) (h : fit t n t xs) :
    charges t xs ≤ (n+1).log2 := by
  have p := packed t n xs t (Nat.le_refl _) h
  rw [show t+1-t = 1 by omega, Nat.mul_one] at p
  apply Classical.byContradiction
  intro hn
  have := (Nat.log2_lt (n := n+1) (k := charges t xs) (by omega)).mp (by omega)
  omega

theorem payments (x : Record) (n : Nat) :
    total x.pays n = min n (x.left+1) - x.beginPay := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    unfold Record.pays
    split <;> omega

theorem sumRows (n : Nat) (xs : List Record) (h : ∀ x ∈ xs, x.left < n) :
    total (fun t => charges t xs) n = cost xs := by
  induction xs with
  | nil =>
    clear h
    induction n with
    | zero => rfl
    | succ k ih => rw [total, ih, charges, Nat.add_zero]
  | cons x xs ih =>
    have hx : x.left < n := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    have dist (k : Nat) : total (fun t => charges t (x::xs)) k =
                          total x.pays k + total (fun t => charges t xs) k := by
      induction k with
      | zero => rfl
      | succ j hj =>
        rw [total, hj, total, total, charges]
        omega
    rw [dist, payments, tail, cost]
    unfold Record.beginPay Record.cost
    omega

/-- All records together can be stored on the cheaper of the two axes. -/
theorem lifetimeBound (n : Nat) (xs : List Record)
    (ends : ∀ x ∈ xs, x.left < n) (fits : ∀ t < n, fit t n t xs) :
    cost xs ≤ n * (n+1).log2 := by
  rw [← sumRows n xs ends]
  suffices ∀ k ≤ n, total (fun t => charges t xs) k ≤ k * (n+1).log2 from
    this n (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro; simp [total]
  | succ j ih =>
    intro h
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (perCut j n xs (fits j (by omega)))

/-- Rank subtraction, including the repeated terminal block. -/
theorem difference (whole suffix kept block copies : Nat)
    (h : whole = kept + suffix) :
    whole - suffix + copies*block = kept + copies*block := by omega

/-- The order statistic in a shifted group preserves the offset of a tie. -/
theorem tieOffset (r s k multiplicity : Nat)
    (h : r ≤ k) (hm : k < r + multiplicity) :
    s ≤ s + (k-r) ∧ s + (k-r) < s + multiplicity ∧
    r + (s + (k-r) - s) = k := by omega

#print axioms lifetimeBound
#print axioms difference
#print axioms tieOffset
end BBWTLifetime
