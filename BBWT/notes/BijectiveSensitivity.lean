import Std

/-! The two local arguments in bijective-sensitivity.md. A word of length n
    is read on indices 0,...,n-1 of a function. Values outside are irrelevant. -/
namespace BijectiveSensitivity

def Earlier (f g : Nat → Nat) (len : Nat) : Prop :=
  ∃ i < len, (∀ j < i, f j = g j) ∧ f i < g i

-- A Lyndon word wins by a strict mismatch against every proper nonempty suffix.
def Lyndon (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ r, 0 < r → r < n → Earlier f (fun i => f (r+i)) (n-r)

-- E reads a cyclic helper starting at a charged endpoint. A is the first
-- gap's upper word, B the next. If h < q, the h letters before the second
-- endpoint would also be the suffix of B.
theorem separated {A B E : Nat → Nat} {n m q h : Nat}
    (la : Lyndon A n) (lb : Lyndon B m) (na : q < n) (mb : q < m)
    (step : 0 < h)
    (first : ∀ i < 2*q, E i = A i)
    (second : ∀ i < q, E (h+i) = B i)
    (back : h < q → ∀ i < h, E i = B (m-h+i)) :
    q ≤ h := by
  by_cases hh : h < q
  · obtain ⟨i, hi, pi, li⟩ := la h step (by omega)
    obtain ⟨j, hj, pj, lj⟩ := lb (m-h) (by omega) (by omega)
    dsimp only at pi li pj lj
    have same : ∀ t < h, B (m-h+t) = A t ∧ B t = A (h+t) := by
      intro t ht
      exact ⟨(back hh t ht).symm.trans (first t (by omega)),
        (second t (by omega)).symm.trans (first _ (by omega))⟩
    by_cases ij : i < j
    · obtain ⟨e, f⟩ := same i (by omega)
      have := pj i ij
      omega
    · obtain ⟨e, f⟩ := same j (by omega)
      by_cases ji : j < i
      · have := pi j ji
        omega
      · have : i = j := by omega
        subst i
        omega
  · omega

def changes : List Nat → Nat
  | x :: y :: xs => (if x = y then 0 else 1) + changes (y :: xs)
  | _ => 0

-- Put the moved 1 between the two 0s instead of inside a nonempty
-- string of 1s. The surrounding boundaries are unchanged.
theorem gain (k : Nat) (tail : List Nat) :
    changes (0 :: 1 :: 0 :: List.replicate (k+1) 1 ++ tail) =
    changes (0 :: 0 :: List.replicate (k+2) 1 ++ tail) + 2 := by
  simp [List.replicate_succ, changes] <;> omega

#print axioms separated
#print axioms gain
end BijectiveSensitivity
