import Std

/-! The exact gap bijection used by algebra-grid.md. Positions 0 and n
belong to both lists. Finiteness is needed only inside this interval. -/
namespace ActiveGaps

def Gap (P : Nat → Prop) (a b : Nat) : Prop :=
  P a ∧ P b ∧ a < b ∧ ∀ x, a < x → x < b → ¬P x

def covers (P : Nat → Prop) (l r : Nat) (g : Nat × Nat) : Prop :=
  Gap P g.1 g.2 ∧ g.1 ≤ l ∧ r ≤ g.2

theorem previous (P : Nat → Prop) (p : P 0) (l : Nat) :
    ∃ i, P i ∧ i ≤ l ∧ ∀ j, P j → j ≤ l → j ≤ i := by
  induction l with
  | zero => exact ⟨0,p,Nat.le_refl _,fun _ _ h => h⟩
  | succ l ih =>
    by_cases h : P (l+1)
    · exact ⟨l+1,h,Nat.le_refl _,fun _ _ e => e⟩
    obtain ⟨i,hi,ile,top⟩ := ih
    refine ⟨i,hi,by omega,?_⟩
    intro j hj bound
    have ne : j ≠ l+1 := fun e => h (e ▸ hj)
    exact top j hj (by omega)

theorem following (P : Nat → Prop) (n r : Nat) (p : P n) (hr : r ≤ n) :
    ∃ i, P i ∧ r ≤ i ∧ i ≤ n ∧ ∀ j, P j → r ≤ j → i ≤ j := by
  obtain ⟨k,hk,hkn,top⟩ := previous (fun x => P (n-x)) (by simpa) (n-r)
  refine ⟨n-k,hk,by omega,by omega,?_⟩
  intro j hj bound
  by_cases h : j ≤ n
  · have eq : n-(n-j) = j := by omega
    have := top (n-j) (by rwa [eq]) (by omega)
    omega
  · omega

theorem enclose (P : Nat → Prop) {n l r : Nat} (p : P 0) (q : P n)
    (lt : l < r) (hr : r ≤ n) (clear : ∀ i, l < i → i < r → ¬P i) :
    ∃ g, covers P l r g := by
  obtain ⟨a,ha,al,pre⟩ := previous P p l
  obtain ⟨b,hb,rb,_,post⟩ := following P n r q hr
  refine ⟨(a,b),⟨ha,hb,by dsimp; omega,?_⟩,al,rb⟩
  intro i ai ib hi
  dsimp at ai ib
  by_cases il : i ≤ l
  · have := pre i hi il
    omega
  by_cases ri : r ≤ i
  · have := post i hi ri
    omega
  exact clear i (by omega) (by omega) hi

theorem unique {P : Nat → Prop} {l r : Nat} {g h : Nat × Nat}
    (lt : l < r) (a : covers P l r g) (b : covers P l r h) : g = h := by
  obtain ⟨⟨ga,gb,_,eg⟩,g1,g2⟩ := a
  obtain ⟨⟨ha,hb,_,eh⟩,h1,h2⟩ := b
  apply Prod.ext
  · rcases Nat.lt_trichotomy g.1 h.1 with e|e|e
    · exact False.elim (eg _ e (by omega) ha)
    · exact e
    · exact False.elim (eh _ e (by omega) ga)
  · rcases Nat.lt_trichotomy g.2 h.2 with e|e|e
    · exact False.elim (eh _ (by omega) e gb)
    · exact e
    · exact False.elim (eg _ (by omega) e hb)

def pair (P Q : Nat → Prop) (l r : Nat) (z : (Nat × Nat) × (Nat × Nat)) :=
  Gap P z.1.1 z.1.2 ∧ Gap Q z.2.1 z.2.2 ∧
  max z.1.1 z.2.1 = l ∧ min z.1.2 z.2.2 = r

theorem intersect {P Q : Nat → Prop} {l r : Nat}
    {z : (Nat × Nat) × (Nat × Nat)} (lt : l < r) (p : pair P Q l r z) :
    Gap (fun j => P j ∨ Q j) l r := by
  obtain ⟨⟨a,b,_,e⟩,⟨c,d,_,f⟩,left,right⟩ := p
  refine ⟨?_,?_,lt,?_⟩
  · by_cases h : z.1.1 = l
    · exact Or.inl (h ▸ a)
    · have h' : z.2.1 = l := by omega
      exact Or.inr (h' ▸ c)
  · by_cases h : z.1.2 = r
    · exact Or.inl (h ▸ b)
    · have h' : z.2.2 = r := by omega
      exact Or.inr (h' ▸ d)
  intro j jl jr hj
  exact hj.elim (e j (by omega) (by omega)) (f j (by omega) (by omega))

theorem bijection (P Q : Nat → Prop) {n l r : Nat}
    (p : P 0) (q : P n) (a : Q 0) (b : Q n) (hr : r ≤ n)
    (gap : Gap (fun j => P j ∨ Q j) l r) :
    ∃ z, pair P Q l r z ∧ ∀ z', pair P Q l r z' → z' = z := by
  obtain ⟨hl,hh,lt,e⟩ := gap
  obtain ⟨g,hg⟩ := enclose P p q lt hr (fun i x y h => e i x y (.inl h))
  obtain ⟨h,hh'⟩ := enclose Q a b lt hr (fun i x y t => e i x y (.inr t))
  have hg' := hg
  have hh'' := hh'
  obtain ⟨⟨_,_,_,eg⟩,g1,g2⟩ := hg'
  obtain ⟨⟨_,_,_,eh⟩,h1,h2⟩ := hh''
  refine ⟨(g,h),⟨hg.1,hh'.1,?_,?_⟩,?_⟩
  · dsimp
    rcases hl with hp | hq
    · have : ¬g.1 < l := fun t => eg _ t (by omega) hp
      omega
    · have : ¬h.1 < l := fun t => eh _ t (by omega) hq
      omega
  · dsimp
    rcases hh with hp | hq
    · have : ¬r < g.2 := fun t => eg _ (by omega) t hp
      omega
    · have : ¬r < h.2 := fun t => eh _ (by omega) t hq
      omega
  · intro z hz
    obtain ⟨u,v,x,y⟩ := hz
    exact Prod.ext (unique lt ⟨u,by omega,by omega⟩ hg)
      (unique lt ⟨v,by omega,by omega⟩ hh')

#print axioms intersect
#print axioms bijection
end ActiveGaps
