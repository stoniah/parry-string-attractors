import BBWT

/-! Interface check against the usual *finite* strict lexicographic comparison
for rotations within a factor and the order between Lyndon factors. -/
namespace LinearBBWT
set_option autoImplicit false

abbrev FinLex (u v : Word) : Prop := List.Lex (· < ·) u v

private theorem finiteTri (u v : Word) : FinLex u v ∨ u = v ∨ FinLex v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl .nil
  | cons a u ih =>
    cases v with
    | nil => exact .inr (.inr .nil)
    | cons b v =>
      rcases Nat.lt_trichotomy a b with h | h | h
      · exact .inl (.rel h)
      · subst b
        rcases ih v with e | e | e
        · exact .inl (.cons e)
        · exact .inr (.inl (by rw [e]))
        · exact .inr (.inr (.cons e))
      · exact .inr (.inr (.rel h))

private theorem prefixBridge {u z : Word} (hu : u ≠ []) (hz : z ≠ []) (hv : Lyndon (u ++ z)) :
    Before (rep u) (rep (u ++ z)) :=
  (leftCompare hu hz).mpr ((rightCompare hu hz).mp (hv.2 u z rfl hu hz))

private theorem commonHead {x y : Nat} {s t : Word} (h : x < y) (p : Word) :
    Before (rep (p ++ x :: s)) (rep (p ++ y :: t)) := by
  rw [← fixed (p ++ x :: s), ← fixed (p ++ y :: t), pre_app, pre_app, preOrd]
  exact ⟨0,fun j hj => by omega,h⟩

private theorem finiteImplies {u v : Word} (h : FinLex u v)
    (hcase : u.length = v.length ∨ (Lyndon u ∧ Lyndon v)) :
    Before (rep u) (rep v) := by
  suffices lemma1 : ∀ (s t : Word), FinLex s t → ∀ p : Word,
      ((p ++ s).length = (p ++ t).length ∨ (Lyndon (p ++ s) ∧ Lyndon (p ++ t))) →
      Before (rep (p ++ s)) (rep (p ++ t)) from lemma1 u v h [] hcase
  intro s t ht
  induction ht with
  | nil =>
    intro p hp
    rw [List.append_nil] at hp ⊢
    rcases hp with eq | ⟨hu,hv⟩
    · simp at eq
    · exact prefixBridge hu.1 (by simp) hv
  | rel h =>
    intro p _
    exact commonHead h p
  | @cons a s t _ ih =>
    intro p hp
    simpa using ih (p ++ [a]) (by simpa using hp)

theorem finiteIffPeriodic {u v : Word}
    (hcase : u.length = v.length ∨ (Lyndon u ∧ Lyndon v)) :
    FinLex u v ↔ Before (rep u) (rep v) := by
  refine ⟨fun h => finiteImplies h hcase, ?_⟩
  intro h
  rcases finiteTri u v with l | e | r
  · exact l
  · subst v
    exact False.elim (Before.irrefl h)
  · exact False.elim (h.asymm (finiteImplies r (hcase.imp Eq.symm And.symm)))

def FinLyndon (w : Word) : Prop :=
  w ≠ [] ∧ ∀ u v : Word, w = u ++ v → u ≠ [] → v ≠ [] → FinLex w (v ++ u)

theorem finiteLyndonIff (w : Word) : FinLyndon w ↔ Lyndon w := by
  rw [lyndonIff]
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨ne, ?_⟩
    intro u v e a b
    exact (finiteIffPeriodic (.inl (by rw [e]; simp [Nat.add_comm]))).mp (h u v e a b)
  · rintro ⟨ne,h⟩
    refine ⟨ne, ?_⟩
    intro u v e a b
    exact (finiteIffPeriodic (.inl (by rw [e]; simp [Nat.add_comm]))).mpr (h u v e a b)

def FinChain (fs : List Word) : Prop :=
  (∀ w ∈ fs, FinLyndon w) ∧ fs.Pairwise (fun u v => ¬ FinLex u v)

theorem finiteChainIff (fs : List Word) : FinChain fs ↔ Chain fs := by
  unfold FinChain Chain
  simp only [finiteLyndonIff]
  constructor
  · rintro ⟨all,h⟩
    refine ⟨all, List.pairwise_iff_getElem.mpr ?_⟩
    intro i j hi hj lt e
    exact List.pairwise_iff_getElem.mp h i j hi hj lt
      ((finiteIffPeriodic (.inr ⟨all _ (List.getElem_mem hi), all _ (List.getElem_mem hj)⟩)).mpr e)
  · rintro ⟨all,h⟩
    refine ⟨all, List.pairwise_iff_getElem.mpr ?_⟩
    intro i j hi hj lt e
    exact List.pairwise_iff_getElem.mp h i j hi hj lt
      ((finiteIffPeriodic (.inr ⟨all _ (List.getElem_mem hi), all _ (List.getElem_mem hj)⟩)).mp e)

theorem arbitraryFiniteFactors (fs : List Word) (h : FinChain fs) :
    bbwt fs.flatten = (sortedKeys (table 0 fs.reverse)).map Key.last :=
  arbitraryFactors fs ((finiteChainIff fs).mp h)

#print axioms finiteIffPeriodic
#print axioms finiteLyndonIff
#print axioms finiteChainIff
#print axioms arbitraryFiniteFactors
end LinearBBWT

namespace LinearBBWT
set_option autoImplicit false

/-- The strict comparison used by transform.py:omega_cmp on nonempty rows. -/
theorem concatIffPeriodic (u v : Word) (hu : u ≠ []) (hv : v ≠ []) :
    FinLex (u ++ v) (v ++ u) ↔ Before (rep u) (rep v) := by
  have eq : (u ++ v).length = (v ++ u).length := by simp [Nat.add_comm]
  rw [finiteIffPeriodic (.inl eq), ← rotatedStream u v hv, towards v hv, rightCompare hu hv]

/-- Tie case for the same comparator. -/
theorem concatTieIff (u v : Word) (hu : u ≠ []) (hv : v ≠ []) :
    u ++ v = v ++ u ↔ rep u = rep v := by
  constructor
  · intro eq
    rcases tri (rep u) (rep v) with e | e | e
    · have h := (concatIffPeriodic u v hu hv).mpr e
      rw [eq] at h
      exact False.elim (Before.irrefl ((finiteIffPeriodic (.inl rfl)).mp h))
    · exact e
    · have h := (concatIffPeriodic v u hv hu).mpr e
      rw [eq] at h
      exact False.elim (Before.irrefl ((finiteIffPeriodic (.inl rfl)).mp h))
  · intro eq
    rcases finiteTri (u ++ v) (v ++ u) with e | e | e
    · have h := (concatIffPeriodic u v hu hv).mp e
      rw [eq] at h
      exact False.elim (Before.irrefl h)
    · exact e
    · have h := (concatIffPeriodic v u hv hu).mp e
      rw [eq] at h
      exact False.elim (Before.irrefl h)

#print axioms concatIffPeriodic
#print axioms concatTieIff
end LinearBBWT
