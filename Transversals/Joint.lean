import Std

/-! Forced continuations and simultaneous witness selection. -/
namespace Transversals.Joint
set_option autoImplicit false

-- A common forced initial makes an exclusion redundant whenever a
-- residual witness exists. No restriction on the smaller language is needed.
theorem dropExclusion {α : Type} (large small : List α → Prop) (a b : α)
    (forced : ∀ s, large s → s.head? = some a)
    (gap : ∃ s, large s ∧ ¬ small s ∧ s.head? ≠ some b) :
    ∀ t, large t → ¬ small t → t.head? ≠ some b := by
  obtain ⟨s, hs, _, hn⟩ := gap
  intro t ht _
  rw [forced t ht, ← forced s hs]
  exact hn

-- A short-chain endpoint is not a long-chain endpoint. The same key
-- denotes the same chain in both tail sets (the chain end).
theorem shortEnds {ι : Type} (size : ι → Nat) (h : Nat) (i : ι) :
    (h ≤ size i ∧ ¬ h+1 ≤ size i) ↔ size i = h := by omega

-- No complete chain with its two forced margins fits in a shorter gap.
theorem noRoom (L g b : Nat) (step : 0 < b) (vertices : 0 < g) (eq : g*b+1 = L) :
    L-2 < (g-1)*b+1+2*(b-1) := by
  have he : g*b = (g-1)*b+b := by
    conv => lhs; lhs; rw [show g = g-1+1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  omega

-- At each endpoint position, a target either misses the first position
-- or has a specific backup. Conflicts separate it from every target there.
theorem avoidColor {ι P C : Type} (hit : P → ι → Prop) (color : ι → C)
    (first : P) (backup : ι → P)
    (separate : ∀ t, hit first t → ∀ u, hit (backup t) u → color t ≠ color u)
    (c : C) : ∃ p, ∀ t, color t = c → ¬ hit p t := by
  by_cases h : ∃ t, hit first t ∧ color t = c
  · obtain ⟨t, ht, hc⟩ := h
    exact ⟨backup t, fun u hu hhit => separate t ht u hhit (hc.trans hu.symm)⟩
  · exact ⟨first, fun u hu hhit => h ⟨u, hhit, hu⟩⟩

-- A start strictly between the chosen endpoint and copied mark,
-- including the copied mark itself, would be a forbidden endpoint.
theorem transfer (endpoint : Nat → Prop) (i j p q : Nat)
    (starts : endpoint i) (gap : ∀ r, p < r → r ≤ q → ¬endpoint r)
    (ord : p ≤ q) (safe : ¬ (i ≤ p ∧ p < j)) : ¬ (i ≤ q ∧ q < j) := by
  intro h
  by_cases le : i ≤ p
  · exact safe ⟨le, by omega⟩
  · exact gap i (by omega) h.1 starts

-- Given local conflicts and valid copying maps, construct one whole
-- transversal per color. Each target is missed at every letter by its row.
theorem joint {A E T C : Type} (pos : A → Nat → Prop)
    (hit : Nat → T → Prop) (color : T → C)
    (owner : A → E) (copy : A → Nat → Nat)
    (eligible : E → Nat → Prop)
    (first : E → Nat) (backup : E → T → Nat)
    (hfirst : ∀ e, eligible e (first e))
    (hbackup : ∀ e t, hit (first e) t → eligible e (backup e t))
    (separate : ∀ e t, hit (first e) t → ∀ u, hit (backup e t) u → color t ≠ color u)
    (valid : ∀ a i, eligible (owner a) i → pos a (copy a i))
    (reflects : ∀ a i, eligible (owner a) i → ∀ t, hit (copy a i) t → hit i t) :
    ∃ mark : C → A → Nat, (∀ c a, pos a (mark c a)) ∧
      ∀ t a, ¬hit (mark (color t) a) t := by
  have pick : ∀ c e, ∃ i, eligible e i ∧ ∀ t, color t = c → ¬hit i t := by
    intro c e
    by_cases h : ∃ t, hit (first e) t ∧ color t = c
    · obtain ⟨t, ht, hc⟩ := h
      exact ⟨backup e t, hbackup e t ht,
        fun u hu hh => separate e t ht u hh (hc.trans hu.symm)⟩
    · exact ⟨first e, hfirst e, fun u hu hh => h ⟨u, hh, hu⟩⟩
  let f := fun c e => Classical.choose (pick c e)
  have spec := fun c e => Classical.choose_spec (pick c e)
  refine ⟨fun c a => copy a (f c (owner a)), ?_, ?_⟩
  · exact fun c a => valid a _ (spec c (owner a)).1
  · intro t a hh
    have h := spec (color t) (owner a)
    exact h.2 t rfl (reflects a _ h.1 t hh)

#print axioms joint
#print axioms dropExclusion
#print axioms shortEnds
#print axioms noRoom
#print axioms avoidColor
#print axioms transfer
end Transversals.Joint
