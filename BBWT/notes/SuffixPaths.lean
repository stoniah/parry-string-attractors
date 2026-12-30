import Std

/-! Local packing argument from suffix-paths.md. X represents text starting D
    symbols before the earlier cut, continued at the later cut by its periodic
    root. Y represents the helper starting D symbols before the first endpoint.
    The factorization, selection of charges and complexity are hand arguments. -/
namespace SuffixPaths

abbrev Stream := Nat → Nat
def atPos (X : Stream) (k : Nat) : Stream := fun i => X (k+i)

def Wins (x y : Stream) (p : Nat) : Prop :=
  ∃ i < p, (∀ j < i, x j = y j) ∧ x i < y i

def Lt (x y : Stream) : Prop := ∃ p, Wins x y p
def Le (x y : Stream) : Prop := ¬ Lt y x

theorem trans {x y z : Stream} (xy : Lt x y) (yz : Lt y z) : Lt x z := by
  obtain ⟨_,i,_,a,b⟩ := xy
  obtain ⟨_,j,_,c,d⟩ := yz
  refine ⟨i+j+1, min i j, by omega, ?_, ?_⟩
  · intro k hk
    exact (a k (by omega)).trans (c k (by omega))
  · rcases Nat.lt_trichotomy i j with h|h|h
    · simp [Nat.min_eq_left (by omega : i ≤ j), ← c i h, b]
    · subst j
      simp only [Nat.min_self]
      omega
    · simp [Nat.min_eq_right (by omega : j ≤ i), a j h, d]

theorem swap {x y z : Stream} {p : Nat} (win : Wins x y p)
    (same : ∀ i < p, y i = z i) : Lt x z := by
  obtain ⟨i,h,a,b⟩ := win
  exact ⟨p,i,h,fun j hj => (a j hj).trans (same j (by omega)),by rwa [← same i h]⟩

theorem prepend {x y : Stream} {k p : Nat}
    (same : ∀ i < p, x (k+i) = y (k+i))
    (tail : Lt (atPos x (k+p)) (atPos y (k+p))) :
    Lt (atPos x k) (atPos y k) := by
  obtain ⟨_,i,_,a,b⟩ := tail
  refine ⟨p+i+1,p+i,by omega,?_,?_⟩
  · intro j hj
    by_cases h : j < p
    · exact same j h
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ j)
      simpa only [atPos,Nat.add_assoc] using a u (by omega)
  · simpa only [atPos,Nat.add_assoc] using b

-- Every suffix of length 1 through D beats this root in lexicographic value.
def SuffixTest (X A : Stream) (k D : Nat) : Prop :=
  ∀ p, 0 < p → p ≤ D → Wins A (atPos X (k-p)) p

-- If two charges are less than D steps apart in chronological order along
-- their helper, the displacement t is either larger than r, smaller, or equal.
theorem forward {X Y A : Stream} {D r t : Nat}
    (near : r < D)
    (first : ∀ j < D, X j = Y j)
    (second : ∀ j < D, X (r+j) = Y (t+j))
    (lyndon : SuffixTest X A D D)
    (low : Lt (atPos X D) (atPos Y D))
    (high : Lt (atPos Y D) A)
    (last : Lt (atPos Y (D+t)) (atPos X (D+r))) :
    D ≤ t := by
  by_cases far : D ≤ t
  · exact far
  exfalso
  rcases Nat.lt_trichotomy r t with h|h|h
  · have s : Lt A (atPos Y D) := by
      apply swap (lyndon (t-r) (by omega) (by omega))
      intro i hi
      have u := second (D-t+i) (by omega)
      unfold atPos
      rwa [show D-(t-r)+i = r+(D-t+i) by omega, show D+i = t+(D-t+i) by omega]
    obtain ⟨_,i,_,_,w⟩ := trans high s
    omega
  · subst t
    have s : Lt (atPos Y D) (atPos X D) := by
      apply prepend (p := r) _ last
      intro i hi
      have u := second (D-r+i) (by omega)
      unfold atPos at *
      rw [show D+i = r+(D-r+i) by omega]
      exact u.symm
    obtain ⟨_,i,_,_,w⟩ := trans low s
    omega
  · have s : Lt A (atPos X D) := by
      apply swap (lyndon (r-t) (by omega) (by omega))
      intro i hi
      have u := second (D-r+i) (by omega)
      have v := first (t+(D-r+i)) (by omega)
      unfold atPos
      rw [show D-(r-t)+i = t+(D-r+i) by omega, show D+i = r+(D-r+i) by omega]
      exact v.trans u.symm
    obtain ⟨_,i,_,_,w⟩ := trans (trans low high) s
    omega

-- In reverse chronological order the match at the earlier cut reads a
-- proper suffix, which would place the later endpoint above its upper root.
theorem reverse {X Y A B : Stream} {D t : Nat}
    (positive : 0 < t)
    (earlier : ∀ j < D, X j = Y (t+j))
    (lyndon : SuffixTest X A D D)
    (roots : Le B A)
    (later : Lt (atPos Y D) B) :
    D ≤ t := by
  by_cases far : D ≤ t
  · exact far
  exfalso
  apply roots
  apply trans _ later
  apply swap (lyndon t positive (by omega))
  intro i hi
  unfold atPos
  rw [show D+i = t+(D-t+i) by omega]
  exact earlier _ (by omega)

#print axioms forward
#print axioms reverse
end SuffixPaths
