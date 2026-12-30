import Std

/-! A string attractor criterion for prefixes of the periodic word
0 1 ... (k-1) 0 1 ... . Indices are zero based, the last endpoint is open.
No cardinality condition on the mark set is needed. -/
namespace Rainbow
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {k n i j p s l : Nat} {M : Nat → Prop}

def hit (M : Nat → Prop) (s l : Nat) : Prop :=
  ∃ p, M p ∧ s ≤ p ∧ p < s+l

def occurs (k n s l : Nat) (M : Nat → Prop) : Prop :=
  ∃ t, t+l ≤ n ∧ hit M t l ∧ ∀ u, u < l → (t+u)%k = (s+u)%k

def attracts (k n : Nat) (M : Nat → Prop) : Prop :=
  ∀ s l, 0 < l → s+l ≤ n → occurs k n s l M

def covers (k n : Nat) (M : Nat → Prop) : Prop :=
  ∀ i, i < k → ∃ p, p < n ∧ M p ∧ p%k = i

def bridge (k n : Nat) (M : Nat → Prop) : Prop :=
  ∃ w, w%k = k-1 ∧ w+(n%k+2) ≤ n ∧ hit M w (n%k+2)

theorem aligned (e : i%k = j%k) (lt : i < j) : i+k ≤ j := by
  have a := Nat.mod_add_div i k
  have b := Nat.mod_add_div j k
  have h : i / k < j / k := by
    apply Nat.lt_of_not_ge; intro h'
    have := Nat.mul_le_mul_left k h'
    omega
  have v := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at v
  omega

theorem shift {t : Nat} (e : t%k = s%k) (bound : t+l ≤ n)
    (hp : hit M t l) : occurs k n s l M := by
  refine ⟨t, bound, hp, fun u _ => ?_⟩
  rw [Nat.add_mod, e, ← Nat.add_mod]

/-- If the aligned candidate extends past the end, shift back to
the last feasible start. Its end is less than k short of the end. -/
theorem slide (hk : k > 0) (hs : s+l ≤ n) (mark : M p)
    (safe : p+k ≤ n) {t : Nat} (eq : t%k = s%k)
    (lo : t ≤ p) (hi : p < t+l) : occurs k n s l M := by
  by_cases ok : t+l ≤ n
  · exact shift eq ok ⟨p, mark, lo, hi⟩
  let a := n-l-s
  have div := Nat.mod_add_div a k
  have sm := Nat.mod_lt a hk
  apply shift (t := s+k*(a/k)) (Nat.add_mul_mod_self_left _ _ _)
  · unfold a at *
    omega
  · exact ⟨p, mark, by unfold a at *; omega, by unfold a at *; omega⟩

theorem sufficient (hk : k > 0) (all : covers k n M)
    (cross : k+n%k < n → bridge k n M) : attracts k n M := by
  intro s l hl hs
  have sk := Nat.mod_lt s hk
  have nk := Nat.mod_lt n hk
  have sd := Nat.mod_add_div s k
  have nd := Nat.mod_add_div n k
  by_cases early : s%k + l ≤ n%k
  · obtain ⟨p,pn,mp,eq⟩ := all (s%k) sk
    apply shift eq _ ⟨p,mp,Nat.le_refl p,by omega⟩
    have d := Nat.mod_add_div p k
    by_cases h : n < n%k+k*(p/k)
    · have a := aligned (show n%k = (n%k+k*(p/k))%k by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]) h
      omega
    · omega
  by_cases middle : s%k + l ≤ k+n%k
  · obtain ⟨p,pn,mp,eq⟩ := all (max (s%k) (n%k)) (by omega)
    have d := Nat.mod_add_div p k
    have room := aligned (show (n%k+k*(p/k))%k = n%k by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]) (by omega)
    apply shift (t := s%k + k*(p/k))
    · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    · omega
    · exact ⟨p,mp,by omega,by omega⟩
  · obtain ⟨w, hw, wn, p, mp, lo, hi⟩ := cross (by omega)
    have d := Nat.mod_add_div w k
    have room := aligned (show (n%k+k*(w/k+1))%k = n%k by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]) (by rw [Nat.mul_succ]; omega)
    rw [Nat.mul_succ] at room
    apply slide hk hs mp (by omega) (t := s%k + k*(w/k))
    · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    · omega
    · omega

theorem criterion (hk : k > 0) (hn : k ≤ n) :
    attracts k n M ↔ covers k n M ∧ (k+n%k < n → bridge k n M) := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨t, endt, ⟨p, mp, lo, up⟩, e⟩ := h i 1 (by decide) (by omega)
      have := e 0 (by decide)
      rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hi] at this
      have pt : p = t := by omega
      exact ⟨p, by omega, mp, by rw [pt, this]⟩
    · intro bound
      obtain ⟨t, endt, hit', e⟩ := h (k-1) (n%k+2) (by omega) (by omega)
      have := e 0 (by omega)
      simp only [Nat.add_zero, Nat.mod_eq_of_lt (show k-1 < k by omega)] at this
      exact ⟨t, this, endt, hit'⟩
  · exact fun h => sufficient hk h.1 h.2

#print axioms criterion
end Rainbow
