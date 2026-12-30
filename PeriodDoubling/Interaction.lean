import Std

/-! Algebra of the membership functions used in interaction.md.
    The input is a list of profiles. Identifying the profiles for the
    period-doubling word requires the separate geometric argument. -/
namespace PeriodDoubling.Interaction
set_option autoImplicit false

abbrev Profile := Nat → Nat → Int

def box (p q : Nat) : Profile :=
  fun x y => if p ≤ x ∧ q ≤ y then 1 else 0

def either (p q r s : Nat) : Profile :=
  fun x y => if (p ≤ x ∧ q ≤ y) ∨ (r ≤ x ∧ s ≤ y) then 1 else 0

def delta (f : Profile) (x y : Nat) :=
  f (x+1) (y+1) + f x y - f (x+1) y - f x (y+1)

def excess (f : Profile) (x y : Nat) :=
  f x y + f 0 0 - f x 0 - f 0 y

def oneSide (f : Profile) : Prop :=
  (∀ x y, f x y = f x 0) ∨ (∀ x y, f x y = f 0 y)

def total (fs : List Profile) : Profile :=
  fun x y => (fs.map (fun f => f x y)).sum

variable {f : Profile} {fs : List Profile} {x y p q r s M : Nat}

theorem oneSide_zero (h : oneSide f) (x y : Nat) :
    delta f x y = 0 ∧ excess f x y = 0 := by
  unfold delta excess
  rcases h with h | h
  · rw [h (x+1) (y+1), h x y, h (x+1) y, h x (y+1), h 0 y]
    omega
  · rw [h (x+1) (y+1), h x y, h (x+1) y, h x (y+1), h x 0]
    omega

theorem additive (h : ∀ f ∈ fs, oneSide f) (x y : Nat) :
    excess (total fs) x y = 0 := by
  induction fs with
  | nil => simp [excess, total]
  | cons g gs ih =>
    have a := (oneSide_zero (h g (by simp)) x y).2
    have b := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [excess, total, List.map_cons, List.sum_cons] at a b ⊢
    omega

def atom (p q x y : Nat) : Int := if p = x+1 ∧ q = y+1 then 1 else 0

theorem box_delta (p q x y : Nat) : delta (box p q) x y = atom p q x y := by
  unfold delta box atom
  repeat' first | omega | split

theorem either_eq (hp : p ≤ r) (hq : s ≤ q) (x y : Nat) :
    either p q r s x y = box p q x y + box r s x y - box r q x y := by
  unfold either box
  repeat' first | omega | split

theorem either_delta (hp : p ≤ r) (hq : s ≤ q) (x y : Nat) :
    delta (either p q r s) x y = atom p q x y + atom r s x y - atom r q x y := by
  rw [← box_delta, ← box_delta, ← box_delta]
  simp only [delta, either_eq hp hq]
  omega

theorem rowFour (p q x y : Nat) :
    delta (either 0 q p 0) x y = -atom p q x y ∧
    excess (either 0 q p 0) x y = -(if 0 < p ∧ p ≤ x ∧ 0 < q ∧ q ≤ y then 1 else 0) := by
  constructor
  · rw [either_delta (Nat.zero_le _) (Nat.zero_le _)]
    simp [atom]
  · unfold excess either
    simp only [Nat.zero_le, and_true, true_and]
    repeat' first | omega | split

theorem diagonalSigns (hp : p < r) (u : p+q=M) (v : r+s=M) (x y : Nat) :
    let d := delta (either p q r s) x y
    (x+y+2 < M → d = 0) ∧ (x+y+2 = M → 0 ≤ d) ∧
    (M < x+y+2 → d = 0 ∨ d = -1) := by
  have hq : s ≤ q := by omega
  dsimp only
  rw [either_delta (Nat.le_of_lt hp) hq]
  unfold atom
  repeat' first | omega | split

-- At most one negative unit per triple already active on both axes.
def loss (M : Nat) (f : Profile) : Int :=
  if f M 0 = 1 ∧ f 0 M = 1 ∧ f 0 0 = 0 then 1 else 0

def binaryMono (f : Profile) : Prop :=
  (∀ x y, f x y = 0 ∨ f x y = 1) ∧
  ∀ x y i j, x ≤ i → y ≤ j → f x y ≤ f i j

theorem loss_bound (h : binaryMono f) (hx : x ≤ M) (hy : y ≤ M) :
    -loss M f ≤ excess f x y := by
  have h1 := h.2 x 0 x y (by omega) (by omega)
  have h2 := h.2 0 y x y (by omega) (by omega)
  have h3 := h.2 x 0 M 0 hx (by omega)
  have h4 := h.2 0 y 0 M (by omega) hy
  have z := h.1 0 0
  have a := h.1 x 0
  have b := h.1 0 y
  have c := h.1 M 0
  have d := h.1 0 M
  unfold loss excess
  split <;> omega

theorem total_bound (hm : ∀ f ∈ fs, binaryMono f) (hx : x ≤ M) (hy : y ≤ M) :
    -(fs.map (loss M)).sum ≤ excess (total fs) x y := by
  induction fs with
  | nil => simp [total, excess]
  | cons g gs ih =>
    have a := loss_bound (hm g (by simp)) hx hy
    have b := ih (fun f hf => hm f (List.mem_cons_of_mem _ hf))
    simp only [excess, total, List.map_cons, List.sum_cons] at a b ⊢
    omega

theorem witness (hM : 2 ≤ M) (hx : 0 < x) (hy : 0 < y)
    (hs : M ≤ x+y) : ∃ p q, p+q = M ∧ 0 < p ∧ 0 < q ∧ p ≤ x ∧ q ≤ y := by
  refine ⟨min x (M-1), M-min x (M-1), ?_⟩
  omega

-- Apply after placing six single-corner witnesses first in the list.
theorem positive (hm : ∀ f ∈ fs, binaryMono f) (hx : x ≤ M) (hy : y ≤ M)
    (losses : (fs.map (loss M)).sum ≤ 3) (a : 0 < p) (b : 0 < q)
    (c : p ≤ x) (d : q ≤ y) :
    0 < excess (total (List.replicate 6 (box p q) ++ fs)) x y := by
  have t := total_bound hm hx hy
  have e : excess (box p q) x y = 1 := by
    unfold box excess
    simp [c, d, Nat.not_le.mpr a, Nat.not_le.mpr b]
  have emb : List.replicate 6 (box p q) ++ fs =
      box p q :: box p q :: box p q :: box p q :: box p q :: box p q :: fs := by rfl
  rw [emb]
  simp only [excess, total, List.map_cons, List.sum_cons] at e t ⊢
  omega

-- Transfer of a lost padded occurrence at the right boundary. The
-- zero run is centered at the endpoint with radius d (or 0).
theorem transfer (a d leftPad rightPad radius x y : Nat)
    (hp : leftPad < d) (hr : radius ≤ d)
    (hspace : 2*d ≤ x+1) (edge : a ≤ y+1)
    (lost : y < radius+rightPad) :
    radius+leftPad ≤ x ∧ a ≤ radius+rightPad := by
  omega

#print axioms additive
#print axioms rowFour
#print axioms diagonalSigns
#print axioms witness
#print axioms positive
#print axioms transfer
end PeriodDoubling.Interaction
