import Std

/-! Guard isolation and composition for BBWT/notes/probes.md.
Streams need not share a period. The source of a marker and the two
observed bits of the incoming stream are explicit hypotheses. -/
namespace BBWTProbe

abbrev Key := Nat → Bool
def Agree (x y : Key) (m : Nat) := ∀ j, j < m → x j = y j
def Earlier (x y : Key) :=
  ∃ d, Agree x y d ∧ x d = false ∧ y d = true

-- A lexicographic interval lies in the common prefix cylinder.
theorem between {a x b : Key} {m : Nat} (pre : Agree a b m)
    (lo : Earlier a x) (hi : Earlier x b) : Agree x b m := by
  obtain ⟨p,hp,ap,xp⟩ := lo
  obtain ⟨q,hq,xq,bq⟩ := hi
  intro j hj
  apply hq
  apply Nat.lt_of_not_ge
  intro h
  have qm : q < m := by omega
  rcases Nat.lt_trichotomy p q with l | e | g
  · have := pre p (by omega)
    have := hq p l
    simp_all
  · subst p
    simp_all
  · have := hp q g
    have := pre q qm
    simp_all

-- Test for the complete marker at offset u, using b as its template.
def MarkerAt (b x : Key) (u w : Nat) :=
  ∀ j, u ≤ j → j < u+w → x j = b j

/-- b = U P^ω with |U|=u>0, |P|=w. The guard witness a shares UP.
Given the marker classification, every old key x from the closed
interval [a,b] must be the guard witness, including at the endpoints. -/
theorem isolated {a b x : Key} {u w : Nat} (pos : 0 < u)
    (pre : Agree a b (u+w)) (before : Earlier a b)
    (ends : b (u-1) = true) (next : b (u+w) = false)
    (classify : MarkerAt b x u w →
      x (u+w) = true ∨ x (u-1) = false ∨ x = a)
    (lo : a = x ∨ Earlier a x) (hi : x = b ∨ Earlier x b) :
    x = a := by
  rcases lo with eq | low
  · exact eq.symm
  have high : Earlier x b := by
    rcases hi with eq | r
    · subst x
      rcases classify (by intro j _ _; rfl) with h | h | h
      · simp_all
      · simp_all
      · subst b
        obtain ⟨d,_,l,r⟩ := before
        simp_all
    · exact r
  have same := between pre low high
  rcases classify (fun j _ hj => same j hj) with h | h | h
  · obtain ⟨d,agree,l,r⟩ := high
    rcases Nat.lt_trichotomy d (u+w) with lt | eq | gt
    · have := same d lt
      simp_all
    · subst d
      simp_all
    · have := agree _ gt
      simp_all
  · have := same (u-1) (by omega)
    simp_all
  · exact h

def edge (a b : Bool) : Nat := if a = b then 0 else 1

def changes (a : Bool) : List Bool → Nat
  | [] => 0
  | b::t => edge a b + changes b t

-- A nonempty output has one run plus its adjacent changes.
def runs : List Bool → Nat
  | [] => 0
  | a::t => 1 + changes a t

theorem context (l : List Bool) (x : Bool) (s t : List Bool) (k : Nat)
    (h : changes x t = changes x s + k) :
    runs (l ++ x::t) = runs (l ++ x::s) + k := by
  induction l with
  | nil => simp [runs, h, Nat.add_assoc]
  | cons y l ih =>
    cases l with
    | nil => simp [runs, changes, h, Nat.add_assoc]
    | cons z r =>
      simp only [List.cons_append, runs, changes] at ih ⊢
      omega

/-- These operations act on whole output lists. No hypothesis that successive
changes are in disjoint neighborhoods is needed. -/
inductive Trace : List Bool → List Bool → Nat → Prop
  | same (s) : Trace s s 0
  | insert (l x r) : Trace (l ++ x::r) (l ++ x::x::r) 0
  | remove (l x r) : Trace (l ++ x::x::r) (l ++ x::r) 0
  | probe (l r) (hit : Bool) :
      Trace (l ++ false::(!hit)::r) (l ++ false::true::(!hit)::r) hit.toNat
  | seq {s t v i j} : Trace s t i → Trace t v j → Trace s v (i+j)

theorem compose {s t : List Bool} {hits : Nat} (h : Trace s t hits) :
    runs t = runs s + 2*hits := by
  induction h with
  | same s => simp
  | insert l x r => apply context; simp [changes, edge]
  | remove l x r => apply context; simp [changes, edge]
  | probe l r hit =>
    apply context
    cases hit <;> simp [changes, edge] <;> omega
  | seq _ _ h1 h2 => omega

theorem padded (s : List Bool) (n : Nat) :
    runs (List.replicate (n+1) false ++ true::s) = runs (true::s)+1 := by
  induction n with
  | zero => simp [runs, changes, edge]; omega
  | succ n ih =>
    rw [List.replicate_succ]
    rw [List.replicate_succ] at ih ⊢
    simp only [List.cons_append, runs, changes, edge, if_true, Nat.zero_add] at ih ⊢
    exact ih

#print axioms between
#print axioms isolated
#print axioms context
#print axioms compose
#print axioms padded
end BBWTProbe
