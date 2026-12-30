import Std

/-! Local order, decoding and run identities for switch.md. The classification
of the factorization and the isolation of the guard rows are hand arguments. -/
namespace BBWTSwitch

-- Within one column the roots have ranks 2k,2k-2,...,2.
def root (k i : Nat) := 2*(k-i)
def threshold (k i : Nat) := 2*(k-i)-1

theorem order (k i : Nat) (hi : i < k) :
    root k (i+1) < threshold k i ∧ threshold k i < root k i := by
  unfold root threshold
  omega

-- Finite symbolic keys after suppressing the common marker and column field.
-- The two tails are arbitrary since the mismatch is within the rank cell.
def earlier : List Nat → List Nat → Prop
  | [], _ => False
  | _, [] => False
  | a::x, b::y => a < b ∨ (a = b ∧ earlier x y)

theorem skip (p x y : List Nat) :
    earlier (p ++ x) (p ++ y) ↔ earlier x y := by
  induction p with
  | nil => simp
  | cons h t ih => simp [earlier, ih]

theorem switchSide (k i : Nat) (hi : i < k) (p x y : List Nat) (on : Bool) :
    earlier (p ++ ((if on then root k (i+1) else root k i) :: x))
            (p ++ (threshold k i :: y)) ↔ on = true := by
  rw [skip]
  obtain ⟨hl, hh⟩ := order k i hi
  cases on <;> simp [earlier, hl, Nat.ne_of_gt hh, Nat.not_lt_of_ge (Nat.le_of_lt hh)]

-- The two possible continuations after the two-copy guard disagree at
-- their fourth bit. Earlier copies have more repetitions before the mismatch.
def repeatWord (p : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => p ++ repeatWord p n

theorem guard (tail x y : List Nat) (n : Nat) :
    let p := 0::0::0::1::tail
    earlier (repeatWord p n ++ (0::0::0::0::x))
            (repeatWord p (n+1) ++ y) := by
  intro p
  induction n with
  | zero => simp [repeatWord, p, earlier]
  | succ n ih =>
    change earlier ((p ++ repeatWord p n) ++ _) ((p ++ repeatWord p (n+1)) ++ _)
    rw [List.append_assoc, List.append_assoc]
    exact (skip p _ _).mpr ih

-- Each data entry present contributes one zero to exactly one side.
def dot : List (Bool × Bool) → Nat
  | [] => 0
  | (a,v)::t => (if a && v then 1 else 0)+dot t

def ones : List (Bool × Bool) → Nat
  | [] => 0
  | (a,_)::t => (if a then 1 else 0)+ones t

def after : List (Bool × Bool) → Nat
  | [] => 0
  | (a,v)::t => (if a && !v then 1 else 0)+after t

def hit : List (Bool × Bool) → Bool
  | [] => false
  | (a,v)::t => (a && v) || hit t

theorem decode (l : List (Bool × Bool)) :
    dot l + after l = ones l ∧ (0 < dot l ↔ hit l = true) := by
  induction l with
  | nil => simp [dot, after, ones, hit]
  | cons x t ih =>
    rcases x with ⟨a,v⟩
    obtain ⟨eq, same⟩ := ih
    cases a <;> cases v <;> simp [dot, after, ones, hit, ← same] <;> omega

def output (l : List (Bool × Bool)) :=
  List.replicate (dot l) false ++ true :: List.replicate (after l) false

theorem access (l : List (Bool × Bool)) :
    (output l).head? = some (!(hit l)) := by
  have h := (decode l).2
  unfold output
  cases hd : dot l with
  | zero =>
    have : hit l = false := by cases hs : hit l <;> simp_all
    simp [this]
  | succ n =>
    have : hit l = true := h.mp (by omega)
    simp [this, List.replicate_succ]

def edge (a b : Bool) := if a = b then 0 else 1

theorem nonhead (a b : Bool) :
    edge a a + edge a b = edge a b := by simp [edge]

theorem probe (l : List (Bool × Bool)) :
    let right := !(hit l)
    edge false true + edge true right =
      edge false right + (if hit l then 2 else 0) := by
  cases ht : hit l <;> decide

#print axioms switchSide
#print axioms guard
#print axioms decode
#print axioms access
#print axioms nonhead
#print axioms probe
end BBWTSwitch
