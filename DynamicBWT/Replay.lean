import Std

/-! Exact FIFO replay of numerical updates during a rebuild. A saved query
does not enter this history. step may act on any semantic state. -/
namespace Replay

variable {State Edit : Type} (step : State → Edit → State)

def work (st : State) (q : List Edit) : List Edit → State × List Edit
  | [] => (st, q)
  | e :: es =>
    work ((q ++ [e]).take 2 |>.foldl step st) ((q ++ [e]).drop 2) es

theorem pending (st : State) (q es : List Edit) :
    (work step st q es).2.length = q.length - es.length := by
  induction es generalizing st q with
  | nil => simp [work]
  | cons e es ih =>
    rw [work, ih]
    simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil]
    omega

theorem consistent (st : State) (q es : List Edit) :
    (work step st q es).2.foldl step (work step st q es).1 =
      (q ++ es).foldl step st := by
  induction es generalizing st q with
  | nil => simp [work]
  | cons e es ih =>
    simp only [work]
    rw [ih, ← List.foldl_append, ← List.append_assoc, List.take_append_drop]
    simp [List.foldl_append]

theorem exchange (st : State) (q es : List Edit) (h : q.length = es.length) :
    work step st q es = ((q ++ es).foldl step st, []) := by
  have empty : (work step st q es).2 = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [pending, h, Nat.sub_self]
  have same := consistent step st q es
  rw [empty, List.foldl_nil] at same
  exact Prod.ext same empty

theorem allowance {m b m' b' : Nat}
    (size : b = max 1 (m / 8)) (next : m' ≤ m + 2*b)
    (other : b' = max 1 (m' / 8)) :
    m + 2*b + 2*b' + 3 < 16*(m+2) ∧ m ≤ 15*b ∧ m ≤ 3*(m-2*b+1) := by
  omega

#print axioms exchange
#print axioms allowance
end Replay
