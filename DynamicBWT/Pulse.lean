import Std

/-! Recover the column function from a sum of ramps. Rows and values are
zero based here, so the two pulse distances are i+1 and r*(p(i)+1). -/
namespace Pulse

def response (xs : List Nat) (d : Nat) : Nat :=
  (xs.map (fun x => d+1-x)).sum

def hits (xs : List Nat) (d : Nat) : Nat :=
  (xs.map (fun x => if x = d then 1 else 0)).sum

theorem difference (xs : List Nat) (a : Nat) :
    response xs (a+2) + response xs a =
    2 * response xs (a+1) + hits xs (a+2) := by
  induction xs with
  | nil => simp [response, hits]
  | cons x xs ih =>
    simp [response, hits] at *
    split <;> omega

theorem present (xs : List Nat) (a : Nat) : 0 < hits xs a ↔ a ∈ xs := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      simp [hits]
      omega
    · simp [hits, h, Ne.symm h] at *
      exact ih

variable {r : Nat}

def code (p : Fin r → Fin r) (i : Fin r) : Nat :=
  i.val + 1 + r * ((p i).val + 1)

def signals (p : Fin r → Fin r) := (List.finRange r).map (code p)

theorem unique {p q : Fin r → Fin r} {i j : Fin r} (h : code p i = code q j) :
    p i = q j := by
  unfold code at h
  apply Fin.ext
  by_cases hn : (p i).val = (q j).val
  · exact hn
  rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
  · have a : r * ((p i).val+1) ≤ r * (q j).val := Nat.mul_le_mul_left r hlt
    rw [Nat.mul_succ r (q j).val] at h
    omega
  · have a : r * ((q j).val+1) ≤ r * (p i).val := Nat.mul_le_mul_left r hgt
    rw [Nat.mul_succ r (p i).val] at h
    omega

theorem recover (p q : Fin r → Fin r)
    (h : ∀ d, d ≤ r+r*r → response (signals p) d = response (signals q) d) :
    p = q := by
  funext i
  have high : code p i ≤ r+r*r := by
    have hu : r * ((p i).val+1) ≤ r*r := Nat.mul_le_mul_left r (p i).isLt
    unfold code
    omega
  have low : 2 ≤ code p i := by
    unfold code
    rw [Nat.mul_succ]
    omega
  let a := code p i - 2
  have ea : a+2 = code p i := by unfold a; omega
  have eq := difference (signals p) a
  rw [h (a+2) (by omega), h a (by omega), h (a+1) (by omega)] at eq
  have eq' := difference (signals q) a
  have count : hits (signals p) (a+2) = hits (signals q) (a+2) := by omega
  rw [ea] at count
  have hp : code p i ∈ signals p := by
    apply List.mem_map.mpr
    exact ⟨i, by unfold List.finRange; exact List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
  have hq := (present _ _).mpr hp
  rw [count, present] at hq
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hq
  have uv := unique hj
  have ji : j = i := by
    unfold code at hj
    rw [uv] at hj
    apply Fin.ext
    omega
  subst j
  exact uv.symm

#print axioms recover
end Pulse
