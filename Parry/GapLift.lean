import Std

/-! Recursive step for Parry/factors.md, expressed in gap coordinates.
A substring with ones is specified by the first and last one indices i,j,
and the lengths l,r of its bounding zero runs. The internal gaps s i
through s (j-1) determine everything in between. Coordinates are integers.
-/
namespace Parry.GapLift
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- Index the m ones from 1. Gap i follows one i. Gap 0 precedes one 1.
-- The parent keeps partial gaps only when longer than q.
def bit (q l : Int) : Int := if q < l then 1 else 0
def first (q a : Int) := 1 - bit q a
def last (m q b : Int) := m - first q b

-- One end, measured inward. After a possible one-letter deletion the
-- first remaining one has index f and is preceded by x zeros. The
-- original leading zero run had length a. Its boundary gap now has
-- label v (arbitrary if excluded from the parent).
def Edge (p q a f x v : Int) : Prop :=
  0 ≤ a ∧ a ≤ p ∧ 0 ≤ x ∧ x ≤ p ∧
  ((f = 1 ∧ a-1 ≤ x ∧ x ≤ a ∧ (q < a → v = p)) ∨
   (f = 2 ∧ a = 0 ∧ x = v ∧ (v = q ∨ v = p)))

def cut (q f x l : Int) := f - bit q l + (if x < l then 1 else 0)

def room (f x i l v : Int) : Prop :=
  f ≤ i ∧ (i = f → l ≤ x) ∧ (f < i → l ≤ v)

theorem cut_range {p q a f x v l : Int} (hq : 1 ≤ q) (hp : q < p)
    (e : Edge p q a f x v) :
    first q a ≤ cut q f x l ∧ cut q f x l ≤ first q a + 1 := by
  unfold cut first bit
  unfold Edge at e
  repeat' first | omega | split

theorem project {p q a f x v i l w : Int} (hp : q < p)
    (e : Edge p q a f x v) (bound : l ≤ p)
    (atEnd : i = f → w = v) (inside : f < i → w = p ∨ w = q) :
    room f x i l w ↔ cut q f x l ≤ i - bit q l ∧ (q < l → w = p) := by
  unfold room cut bit
  unfold Edge at e
  repeat' first | omega | split

-- Equal words after translating all gap indices by t.
def Same (s : Int → Int) (i j t : Int) : Prop :=
  ∀ d, i ≤ d → d ≤ j → s (d+t) = s d

-- The marked gap cannot be the initial long gap in a nonsingleton.
def Shared (s : Int → Int) (marked : Int → Prop) (p A B : Int) : Prop :=
  ∀ L R, A ≤ L → L ≤ A+1 → B-1 ≤ R → R ≤ B →
    ∀ i j, L ≤ i → i ≤ j → j ≤ R →
      ∃ t d, L ≤ i+t ∧ j+t ≤ R ∧ Same s i j t ∧
        marked d ∧ i+t ≤ d ∧ d ≤ j+t ∧ (d = i+t → i < j → s d ≠ p)

structure Window (s : Int → Int) (m p q a b f g x y : Int) : Prop where
  positive : 1 ≤ q
  longer : q < p
  left : Edge p q a f x (s (f-1))
  right : Edge p q b (m+1-g) y (s g)
  labels : ∀ i, 1 ≤ i → i < m → s i = p ∨ s i = q
  pair : ∃ h, 1 ≤ h ∧ h+1 < m ∧ s h = p ∧ s (h+1) = q

variable {s : Int → Int} {marked : Int → Prop}
variable {m p q a b f g x y i j l r : Int}

def Fits (s : Int → Int) (m f g x y i j l r : Int) : Prop :=
  room f x i l (s (i-1)) ∧ room (m+1-g) y (m+1-j) r (s j)

theorem projection (w : Window s m p q a b f g x y) (ij : i ≤ j)
    (hl : l ≤ p) (hr : r ≤ p) :
    Fits s m f g x y i j l r ↔
    cut q f x l ≤ i - bit q l ∧ j-1+bit q r ≤ m - cut q (m+1-g) y r ∧
    (q < l → s (i-1) = p) ∧ (q < r → s j = p) := by
  have E := w.left
  have F := w.right
  unfold Edge at E F
  by_cases bounds : f ≤ i ∧ j ≤ g
  · have L := project (i := i) (w := s (i-1)) w.longer w.left hl
      (by intro h; rw [h]) (by intro h; exact w.labels _ (by omega) (by omega))
    have R := project (i := m+1-j) (w := s j) w.longer w.right hr
      (by intro h; rw [show j = g by omega])
      (by intro h; exact w.labels _ (by omega) (by omega))
    unfold Fits
    rw [L, R]
    omega
  · unfold Fits room cut
    repeat' first | omega | split

theorem internal (w : Window s m p q a b f g x y)
    (H : Shared s marked p (first q a) (last m q b)) :
    (∃ d, 1 ≤ d ∧ d < m ∧ marked d ∧ s d = p) ∧
    (∃ d, 2 ≤ d ∧ d < m ∧ marked d ∧ s (d-1) = p ∧ s d = q) := by
  obtain ⟨h, lo, hi, long, short⟩ := w.pair
  have C := H 1 (m-1) (by unfold first bit; split <;> omega)
    (by unfold first bit; split <;> omega)
    (by unfold last first bit; split <;> omega)
    (by unfold last first bit; split <;> omega)
  constructor
  · obtain ⟨t, d, b₁, b₂, eq, md, u, v, _⟩ :=
      C h h lo (by omega) (by omega)
    exact ⟨d, by omega, by omega, md, by rw [show d = h+t by omega, eq h (by omega) (by omega), long]⟩
  obtain ⟨t, d, b₁, b₂, eq, md, u, v, ex⟩ :=
    C h (h+1) lo (by omega) (by omega)
  have initial := (eq h (by omega) (by omega)).trans long
  have second := (eq (h+1) (by omega) (by omega)).trans short
  have neq : d ≠ h+t := by
    intro e
    exact ex e (by omega) (e ▸ initial)
  exact ⟨d, by omega, by omega, md, by rw [show d-1 = h+t by omega, initial],
    by rw [show d = h+1+t by omega, second]⟩

-- A short label marks one d. A long label marks the second zero after
-- one d. This predicate only uses hits from the first one onwards.
def Hit (s : Int → Int) (p q i j r d : Int) : Prop :=
  i ≤ d ∧ ((d < j ∧ (s d = q ∨ s d = p)) ∨
    (d = j ∧ (s d = q ∨ (s d = p ∧ 2 ≤ r))))

theorem short_hit (w : Window s m p q a b f g x y)
    (H : Shared s marked p (first q a) (last m q b))
    (hl : l ≤ p) (hr : r ≤ q) :
    ∃ d, marked d ∧ Fits s m f g x y d d l r ∧ Hit s p q d d r d := by
  obtain ⟨d, dlo, dhi, md, L, R⟩ := (internal w H).2
  have E := w.left
  have F := w.right
  unfold Edge at E F
  refine ⟨d, md, ?_, by unfold Hit; omega⟩
  unfold Fits room
  have lp : d = f → x = p := by
    intro e
    rw [e] at L
    omega
  have rp : d = g → y = q := by
    intro e
    rw [e] at R
    omega
  omega

theorem bit_bounds (q a : Int) : 0 ≤ bit q a ∧ bit q a ≤ 1 := by
  unfold bit
  split <;> omega

theorem lift (w : Window s m p q a b f g x y)
    (H : Shared s marked p (first q a) (last m q b))
    (hl : 0 ≤ l ∧ l ≤ p) (hr : 0 ≤ r ∧ r ≤ p)
    (ij : i ≤ j) (ok : Fits s m f g x y i j l r) :
    ∃ t d, marked d ∧ Fits s m f g x y (i+t) (j+t) l r ∧
      Same s i (j-1) t ∧ Hit s p q (i+t) (j+t) r d := by
  by_cases single : i = j ∧ r ≤ q
  · obtain ⟨d, md, good, hit⟩ := short_hit w H hl.2 single.2
    refine ⟨d-i, d, md, ?_⟩
    rw [show i+(d-i) = d by omega, show j+(d-i) = d by omega]
    exact ⟨good, by intro z lo hi; omega, hit⟩
  have L := cut_range (l := l) w.positive w.longer w.left
  have R := cut_range (l := r) w.positive w.longer w.right
  obtain ⟨lo, hi, left, right⟩ := (projection w ij hl.2 hr.2).mp ok
  have bl := bit_bounds q l
  have br := bit_bounds q r
  have ineq : i - bit q l ≤ j-1+bit q r := by
    by_cases h : q < r
    · rw [show bit q r = 1 by simp [bit, h]]; omega
    omega
  obtain ⟨t, d, dlo, dhi, eq, md, u, v, ex⟩ := H (cut q f x l)
    (m - cut q (m+1-g) y r) L.1 L.2 (by unfold last; omega) (by unfold last; omega)
    _ _ lo ineq hi
  have left' : q < l → s (i+t-1) = p := by
    intro h
    have b : bit q l = 1 := by simp [bit, h]
    rw [show i+t-1 = i-1+t by omega, eq (i-1) (by omega) (by omega), left h]
  have right' : q < r → s (j+t) = p := by
    intro h
    have b : bit q r = 1 := by simp [bit, h]
    rw [eq j (by omega) (by omega), right h]
  have fit : Fits s m f g x y (i+t) (j+t) l r := by
    apply (projection w (by omega) hl.2 hr.2).mpr
    exact ⟨by omega, by omega, left', right'⟩
  refine ⟨t, d, md, fit, fun z lo' hi' => eq z (by omega) (by omega), ?_⟩
  have low : i+t ≤ d := by
    apply Classical.byContradiction; intro h
    have big : q < l := by
      apply Classical.byContradiction; intro h'
      have b : bit q l = 0 := by simp [bit, h']
      omega
    apply ex (by omega)
    · by_cases h' : q < r
      · rw [show bit q r = 1 by simp [bit, h']]; omega
      omega
    rw [show d = i+t-1 by omega, left' big]
  refine ⟨low, ?_⟩
  by_cases mid : d < j+t
  · have E := w.left
    have F := w.right
    unfold Edge at E F
    unfold Fits room at fit
    exact .inl ⟨mid, (w.labels d (by omega) (by omega)).symm⟩
  have needed : q < r := by
    apply Classical.byContradiction; intro h
    have b : bit q r = 0 := by simp [bit, h]
    omega
  have pos := w.positive
  exact .inr ⟨by omega, .inr ⟨by rw [show d = j+t by omega, right' needed], by omega⟩⟩

-- A marked complete long gap stays intact in every child trim. Select
-- an interval of n zeros containing its second zero after the first
-- letter of the occurrence, except when n = 1.
theorem zeros (w : Window s m p q a b f g x y)
    (H : Shared s marked p (first q a) (last m q b)) (n : Int) (hn : 1 ≤ n ∧ n ≤ p) :
    ∃ d z, marked d ∧ 1 ≤ d ∧ d < m ∧ s d = p ∧
      1 ≤ z ∧ z+n-1 ≤ p ∧ z ≤ 2 ∧ 2 ≤ z+n-1 ∧ (1 < n → z < 2) := by
  obtain ⟨d, lo, hi, md, long⟩ := (internal w H).1
  have pos := w.positive
  have more := w.longer
  exact ⟨d, if n = 1 then 2 else 1, md, lo, hi, long, by split <;> omega⟩

#print axioms cut_range
#print axioms projection
#print axioms internal
#print axioms lift
#print axioms zeros
end Parry.GapLift
