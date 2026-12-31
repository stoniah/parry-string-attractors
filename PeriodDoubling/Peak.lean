import PeriodDoubling.Interaction

/-! Extension for arbitrary marked sets and the row 2 peak from its profiles.
    The finite seed matches, dyadic tests and list of profiles are external. -/
namespace PeriodDoubling.Extension
set_option autoImplicit false

-- Half-open intervals with absolute, zero-based indices.
variable {α : Type} {D : Nat → α} {A : Nat → Prop} {l L s b d R : Nat}

def covers (D : Nat → α) (A : Nat → Prop) (L R : Nat) : Prop :=
  ∀ i j, L ≤ i → i < j → j ≤ R →
  ∃ t, L ≤ t ∧ t+(j-i) ≤ R ∧
    (∀ a, i ≤ a → a < j → D a = D (t+(a-i))) ∧
    ∃ m, A m ∧ t ≤ m ∧ m < t+(j-i)

-- A prefix block at s of length b has a copy at s+d.
-- They agree back to l. These are the only possible nonnegative shifts.
theorem extend (left : l ≤ L) (start : L ≤ s)
    (room : s+b+d ≤ R) (shift : L ≤ l+d)
    (copy : ∀ a, l ≤ a → a < s+b → D a = D (a+d))
    (unique : ∀ w, s+b+w ≤ R →
      (∀ a, s ≤ a → a < s+b → D a = D (a+w)) → w = 0 ∨ w = d)
    (old : covers D A L R) : covers D A l R := by
  intro i j li ij jr
  by_cases inside : L ≤ i
  · obtain ⟨t, tl, tr, h, m⟩ := old i j inside ij jr
    exact ⟨t, by omega, tr, h, m⟩
  by_cases short : j ≤ s+b
  · obtain ⟨t, tl, tr, h, m⟩ := old (i+d) (j+d) (by omega) (by omega) (by omega)
    rw [show j+d-(i+d) = j-i by omega] at tr m
    refine ⟨t, by omega, tr, ?_, m⟩
    intro a ia aj
    rw [copy a (by omega) (by omega), h (a+d) (by omega) (by omega),
      show a+d-(i+d) = a-i by omega]
  obtain ⟨t, tl, tr, h, m, am, mt, mj⟩ := old L j (by omega) (by omega) jr
  have two : t-L = 0 ∨ t-L = d := by
    apply unique _ (by omega)
    intro a sa ab
    rw [h a (by omega) (by omega), show t+(a-L) = a+(t-L) by omega]
  refine ⟨i+(t-L), by omega, by omega, ?_, m, am, by omega, by omega⟩
  intro a ia aj
  by_cases la : L ≤ a
  · rw [h a la aj, show t+(a-L) = i+(t-L)+(a-i) by omega]
  rcases two with e | e
  · rw [show i+(t-L)+(a-i) = a by omega]
  · rw [show i+(t-L)+(a-i) = a+d by omega]
    exact copy a (by omega) (by omega)

#print axioms extend
end PeriodDoubling.Extension

namespace PeriodDoubling.Interaction
set_option autoImplicit false
set_option maxHeartbeats 1500000

def joint (M : Nat) (f : Profile) : Prop :=
  ∃ p q, p ≤ q ∧ 0 < q ∧ p < M ∧ q ≤ M ∧ f = either p (M-p) q (M-q)

variable {M x y : Nat} {f : Profile} {fs : List Profile}

theorem pointPeak (m : 2 ≤ M) (h : joint M f) (x y : Nat) :
    excess f x y ≤ excess f (M-1) (M-1) ∧
    excess f (M-1) (M-1) = 1 - loss M f := by
  obtain ⟨p,q,pq,hq,hp,le,rfl⟩ := h
  by_cases e : p = 0 ∧ q = M
  · obtain ⟨rfl,rfl⟩ := e
    unfold excess loss either
    simp only [Nat.sub_self, Nat.sub_zero, Nat.zero_le, true_and, and_true]
    repeat' first | omega | split
  have peak : excess (either p (M-p) q (M-q)) (M-1) (M-1) = 1 := by
    unfold excess either
    repeat' first | omega | split
  rw [peak]
  constructor
  · unfold excess either
    repeat' first | omega | split
  · unfold loss either
    repeat' first | omega | split

theorem peak (m : 2 ≤ M) (h : ∀ f ∈ fs, joint M f) (x y : Nat) :
    excess (total fs) x y ≤ excess (total fs) (M-1) (M-1) ∧
    (excess (total fs) x y = excess (total fs) (M-1) (M-1) →
      ∀ f ∈ fs, excess f x y = excess f (M-1) (M-1)) ∧
    excess (total fs) (M-1) (M-1) = (fs.length : Int) - (fs.map (loss M)).sum := by
  induction fs with
  | nil => simp [total, excess]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := pointPeak m (h g (by simp)) x y
    obtain ⟨c,d,e⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [total, excess, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one] at a b c d e ⊢
    refine ⟨by omega, ?_, by omega⟩
    intro eq f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · exact d (by omega) f mem

theorem uniquePeak (m : 2 ≤ M) (h : ∀ f ∈ fs, joint M f)
    (lo : box 1 (M-1) ∈ fs) (hi : box (M-1) 1 ∈ fs)
    (a : either 1 (M-1) M 0 ∈ fs) (b : either 0 M (M-1) 1 ∈ fs)
    (eq : excess (total fs) x y = excess (total fs) (M-1) (M-1)) :
    x = M-1 ∧ y = M-1 := by
  have same := (peak m h x y).2.1 eq
  have xl := same _ hi
  have yl := same _ lo
  have xu := same _ a
  have yu := same _ b
  simp only [excess, box, either, Nat.zero_le, true_and, and_true] at xl yl xu yu
  have left : M-1 ≤ x := by clear yl xu yu; repeat' first | omega | split at xl
  have right : M-1 ≤ y := by clear xl xu yu; repeat' first | omega | split at yl
  constructor
  · clear xl yl yu
    repeat' first | omega | split at xu
  · clear xl yl xu
    repeat' first | omega | split at yu

#print axioms peak
#print axioms uniquePeak
end PeriodDoubling.Interaction
