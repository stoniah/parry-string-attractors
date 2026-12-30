import Std

/-! Projection step in slice.md §3. Every positive stride is the m-coordinate
of a recession direction. The caller supplies the bounded integral base, the
list of removed copies, and closure under adding the indicated directions. -/
namespace BBWTProjection

set_option autoImplicit false

private theorem repeatValue (n : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := hf 0 (Nat.le_refl _); omega
  | succ n ih =>
    by_cases h : ∃ i, i ≤ n ∧ f i = f (n+1)
    · obtain ⟨i, hi, e⟩ := h
      exact ⟨i, n+1, by omega, Nat.le_refl _, e⟩
    have ne (i : Nat) (hi : i ≤ n) : f i ≠ f (n+1) := fun e => h ⟨i,hi,e⟩
    let g (i : Nat) := if f i = n then f (n+1) else f i
    have hg (i : Nat) (hi : i ≤ n) : g i < n := by
      have := hf i (by omega)
      have := hf (n+1) (by omega)
      have := ne i hi
      unfold g
      split <;> omega
    obtain ⟨i,j,hij,hj,e⟩ := ih g hg
    refine ⟨i,j,hij,by omega,?_⟩
    have h₁ := ne i (by omega)
    have h₂ := ne j hj
    unfold g at e
    split at e <;> split at e <;> omega

private theorem total (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

private theorem prefixSum (l : List Nat) (i : Nat) :
    (l.take i).sum + (l.drop i).sum = l.sum := by
  rw [← total, List.take_append_drop]

private theorem monoPrefix (l : List Nat) (i j : Nat) (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  have t := prefixSum (l.take j) i
  rw [List.take_take, Nat.min_eq_left h] at t
  omega

theorem shorten (l : List Nat) (h : Nat) (hp : 0 < h) :
    ∃ r : List Nat, r ⊆ l ∧ r.length < h ∧ r.sum ≤ l.sum ∧ r.sum % h = l.sum % h := by
  by_cases small : l.length < h
  · exact ⟨l,fun _ e => e,small,Nat.le_refl _,rfl⟩
  obtain ⟨i,j,hij,hj,eq⟩ := repeatValue h (fun i => (l.take i).sum % h)
    (fun _ _ => Nat.mod_lt _ hp)
  let t := l.take i ++ l.drop j
  have ht : t.length < l.length := by
    simp only [t, List.length_append, List.length_take, List.length_drop]
    omega
  obtain ⟨r,sub,len,le,md⟩ := shorten t h hp
  refine ⟨r,?_,len,Nat.le_trans le ?_,md.trans ?_⟩
  · intro a ha
    rcases List.mem_append.mp (sub ha) with p|p
    · exact List.mem_of_mem_take p
    · exact List.mem_of_mem_drop p
  · have := monoPrefix l i j (by omega)
    have := prefixSum l j
    unfold t
    rw [total]
    omega
  · change (l.take i).sum % h = (l.take j).sum % h at eq
    unfold t
    rw [total, ← Nat.mod_add_mod, eq, Nat.mod_add_mod, prefixSum]
termination_by l.length

private theorem bound {H : Nat} (l : List Nat) (hi : ∀ x ∈ l, x ≤ H) :
    l.sum ≤ l.length * H := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
    have := hi a (by simp)
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem progression (P : Nat → Prop) (D H b h : Nat) (hs : List Nat)
    (base : b ≤ D*H) (pos : 0 < h)
    (small : ∀ x ∈ h::hs, x ≤ H)
    (stable : ∀ r : List Nat, r ⊆ h::hs → ∀ j, P (b+r.sum+h*j)) :
    h ≤ H ∧ ∃ c t, c ≤ (D+H)*H ∧ b+(h::hs).sum = c+h*t ∧ ∀ j, P (c+h*j) := by
  have hh := small h (by simp)
  obtain ⟨r,sub,len,le,md⟩ := shorten (h::hs) h pos
  have rbound := Nat.le_trans (bound r (H := H) (fun x hx => small x (sub hx)))
    (Nat.mul_le_mul_right H (show r.length ≤ H by omega))
  refine ⟨hh,b+r.sum,(h::hs).sum/h-r.sum/h,?_,?_,stable r sub⟩
  · rw [Nat.add_mul]
    omega
  · have := Nat.mod_add_div r.sum h
    have := Nat.mod_add_div (h::hs).sum h
    rw [Nat.mul_sub]
    omega

#print axioms shorten
#print axioms progression
end BBWTProjection
