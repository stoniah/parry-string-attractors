import Std

/-! String attractors of binary non-simple Parry words.
    Characters x i use zero-based offsets. A mark z uses one-based numbering.
    The factor starting at offset r of length k occupies positions r+1,...,r+k. -/
namespace Parry

set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Stream := Nat → Bool

def Same (x : Stream) (r t k : Nat) : Prop :=
  ∀ i, i < k → x (r+i) = x (t+i)

def Hit (r k z : Nat) : Prop := r < z ∧ z ≤ r+k

def Covers (x : Stream) (m a b : Nat) : Prop :=
  ∀ r k, 0 < k → r+k ≤ m →
    ∃ t, t+k ≤ m ∧ Same x r t k ∧ (Hit t k a ∨ Hit t k b)

def Attractor (x : Stream) (m : Nat) (marks : List Nat) : Prop :=
  (∀ z ∈ marks, 1 ≤ z ∧ z ≤ m) ∧
  ∀ r k, 0 < k → r+k ≤ m →
    ∃ t, t+k ≤ m ∧ Same x r t k ∧ ∃ z ∈ marks, Hit t k z

def Minimum (x : Stream) (m g : Nat) : Prop :=
  (∃ marks, Attractor x m marks ∧ marks.length = g) ∧
  ∀ marks, Attractor x m marks → g ≤ marks.length

def Period (x : Stream) (m d : Nat) : Prop := ∀ j, j+d < m → x j = x (j+d)

variable {x : Stream} {r t k u m d : Nat}

theorem Same.refl (x : Stream) (r k : Nat) : Same x r r k := fun _ _ => rfl

theorem Same.symm (h : Same x r t k) : Same x t r k := fun i hi => (h i hi).symm

theorem Same.trans (h : Same x r t k) (g : Same x t u k) : Same x r u k :=
  fun i hi => (h i hi).trans (g i hi)

theorem Same.inside {i j l : Nat} (h : Same x r t k)
    (lo : r ≤ i) (hi : i+l ≤ r+k) (shift : i+t = j+r) : Same x i j l := by
  intro z hz
  have H := h (i+z-r) (by omega)
  rwa [show r+(i+z-r) = i+z by omega, show t+(i+z-r) = j+z by omega] at H

theorem Period.jump (h : Period x m d) (i : Nat)
    (hi : r+i*d+k ≤ m) : Same x r (r+i*d) k := by
  induction i with
  | zero => simpa using Same.refl x r k
  | succ i ih =>
    rw [Nat.succ_mul] at hi ⊢
    refine (ih (by omega)).trans ?_
    intro z hz
    have H := h (r+i*d+z) (by omega)
    rwa [show r+i*d+z+d = r+(i*d+d)+z by omega] at H

theorem Period.first (h : Period x m d) (hd : 0 < d)
    (hi : r+k ≤ m) : ∃ t, t < d ∧ t+k ≤ m ∧ Same x r t k := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hr : r < d
    · exact ⟨r, hr, hi, .refl _ _ _⟩
    obtain ⟨t, ht, hm, hs⟩ := ih (r-d) (by omega) (by omega)
    refine ⟨t, ht, hm, Same.trans ?_ hs⟩
    intro z hz
    have H := h (r-d+z) (by omega)
    rw [show r-d+z+d = r+z by omega] at H
    exact H.symm

-- Shift one period at a time, stopping once the new mark is reached.
theorem Period.move (h : Period x m d) {a : Nat} (i : Nat)
    (room : a+i*d+d ≤ m+1) (hi : r+k ≤ m) (hit : Hit r k a) :
    ∃ t, t+k ≤ m ∧ Same x r t k ∧ Hit t k (a+i*d) := by
  induction i with
  | zero => exact ⟨r, hi, .refl _ _ _, by simpa using hit⟩
  | succ i ih =>
    rw [Nat.succ_mul] at room ⊢
    obtain ⟨t, ht, hs, hh⟩ := ih (by omega)
    unfold Hit at hh
    by_cases c : a+(i*d+d) ≤ t+k
    · exact ⟨t, ht, hs, by unfold Hit; omega⟩
    have ht' : t+d+k ≤ m := by omega
    refine ⟨t+d, ht', hs.trans ?_, by unfold Hit; omega⟩
    simpa using (h.jump (r := t) (k := k) 1 (by simpa using ht'))


/- A finite word is only observed at offsets strictly below its length.
   repEnd A p B represents A^p followed by B. -/
structure Word where
  len : Nat
  bit : Stream

def repEnd (A : Word) (p : Nat) (B : Word) : Word :=
  ⟨p*A.len+B.len, fun i => if i < p*A.len then A.bit (i%A.len)
                           else B.bit (i-p*A.len)⟩

structure Directive where
  p : Nat → Nat
  q : Nat → Nat
  pos : ∀ n, 1 ≤ q n
  lt : ∀ n, q n < p n

def constant (p q : Nat) (hq : 1 ≤ q) (hp : q < p) : Directive :=
  ⟨fun _ => p, fun _ => q, fun _ => hq, fun _ => hp⟩

-- Step n (zero based) constructs blocks n+1 from blocks n.
def blocks (c : Directive) : Nat → Word × Word
  | 0 => (⟨1, fun _ => false⟩, ⟨1, fun _ => true⟩)
  | n+1 =>
    let w := blocks c n
    (repEnd w.1 (c.p n) w.2, repEnd w.1 (c.q n) w.2)

variable (c : Directive)
def X (n : Nat) := (blocks c n).1
def Y (n : Nat) := (blocks c n).2
def L (n : Nat) := (X c n).len
def M (n : Nat) := (Y c n).len

@[simp] theorem Lzero : L c 0 = 1 := rfl
@[simp] theorem Mzero : M c 0 = 1 := rfl
theorem Ls (n : Nat) : L c (n+1) = c.p n * L c n + M c n := rfl
theorem Ms (n : Nat) : M c (n+1) = c.q n * L c n + M c n := rfl

theorem two (n : Nat) : 2 ≤ c.p n := by
  have := c.pos n
  have := c.lt n
  omega

theorem Mpos (n : Nat) : 0 < M c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Ms]; omega

theorem twice (n : Nat) : 2 * L c n ≤ c.p n * L c n :=
  Nat.mul_le_mul_right _ (two c n)

theorem grows (n : Nat) : 2*L c n < L c (n+1) := by
  have := twice c n
  have := Mpos c n
  rw [Ls]
  omega

theorem Lbig (n : Nat) : n < L c n := by
  induction n with
  | zero => simp
  | succ n ih => have := grows c n; omega

theorem diff (n : Nat) : M c (n+1) + L c n ≤ L c (n+1) := by
  have H := Nat.mul_le_mul_right (L c n) (c.lt n)
  change (c.q n + 1) * L c n ≤ _ at H
  rw [Nat.succ_mul] at H
  rw [Ms, Ls]
  omega

theorem Mle (n : Nat) : M c n ≤ L c n := by
  cases n with
  | zero => simp
  | succ n => have := diff c n; omega

theorem Mlarge (n : Nat) : L c n < M c (n+1) := by
  have H := Nat.mul_le_mul_right (L c n) (c.pos n)
  rw [Nat.one_mul] at H
  have := Mpos c n
  rw [Ms]
  omega

theorem growPrefix (n i : Nat) (hi : i < L c n) :
    (X c (n+1)).bit i = (X c n).bit i := by
  have := twice c n
  change (if i < c.p n * L c n then (X c n).bit (i % L c n)
          else (Y c n).bit (i - c.p n * L c n)) = _
  rw [if_pos (by omega), Nat.mod_eq_of_lt hi]

theorem nested {n j i : Nat} (hn : n ≤ j) (hi : i < L c n) :
    i < L c j ∧ (X c j).bit i = (X c n).bit i := by
  induction j with
  | zero =>
    have he : n = 0 := by omega
    subst n
    exact ⟨hi,rfl⟩
  | succ j ih =>
    by_cases h : n = j+1
    · subst n; exact ⟨hi,rfl⟩
    obtain ⟨hl, he⟩ := ih (by omega)
    have := grows c j
    exact ⟨by omega, (growPrefix c j i hl).trans he⟩

def word : Stream := fun i => (X c i).bit i

theorem atX {n i : Nat} (hi : i < L c n) : word c i = (X c n).bit i := by
  rcases Nat.le_total n i with h|h
  · exact (nested c h hi).2
  · exact (nested c h (Lbig c i)).2.symm

theorem zeroBit : word c 0 = false := rfl

theorem yClose (n : Nat) :
    (∀ i, i+1 < M c n → (Y c n).bit i = (X c n).bit i) ∧
    (Y c n).bit (M c n - 1) = true ∧ (X c n).bit (M c n - 1) = false := by
  induction n with
  | zero => exact ⟨by simp, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have := Mpos c n
    have := Mle c n
    have B := diff c n
    rw [Ls, Ms] at B
    have hx (i : Nat) : (X c (n+1)).bit i =
        if i < c.p n*L c n then (X c n).bit (i%L c n)
        else (Y c n).bit (i-c.p n*L c n) := rfl
    have hy (i : Nat) : (Y c (n+1)).bit i =
        if i < c.q n*L c n then (X c n).bit (i%L c n)
        else (Y c n).bit (i-c.q n*L c n) := rfl
    rw [Ms]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [hx, hy, if_pos (show i < c.p n*L c n by omega)]
      split
      · rfl
      · rw [ih1 _ (by omega)]
        have he : i % L c n = i-c.q n*L c n := by
          calc
            _ = (i-c.q n*L c n + c.q n*L c n) % L c n := by congr 1; omega
            _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [he]
    · rw [hy, if_neg (by omega), show c.q n*L c n + M c n - 1 - c.q n*L c n
          = M c n - 1 by omega, ih2]
    · rw [hx, if_pos (by omega), show c.q n*L c n + M c n - 1 =
          M c n - 1 + c.q n*L c n by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega), ih3]


theorem modPrefix (n i : Nat) (hi : i+1 < L c (n+1)) :
    word c i = (X c n).bit (i % L c n) := by
  rw [atX c (n := n+1) (by omega)]
  change (if i < c.p n * L c n then (X c n).bit (i % L c n)
          else (Y c n).bit (i - c.p n * L c n)) = _
  rw [Ls] at hi
  split
  · rfl
  · have := Mle c n
    rw [(yClose c n).1 _ (by omega)]
    have he : i % L c n = i-c.p n*L c n := by
      calc
        _ = (i-c.p n*L c n + c.p n*L c n) % L c n := by congr 1; omega
        _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [he]

theorem per (n : Nat) : Period (word c) (L c (n+1)-1) (L c n) := by
  intro i hi
  rw [modPrefix c n _ (by omega), modPrefix c n (i+L c n) (by omega),
    Nat.add_mod_right]

theorem lastOne (n : Nat) : word c (L c (n+1)-1) = true := by
  have := grows c n
  have := Mpos c n
  rw [atX c (n := n+1) (by omega)]
  let i := L c (n+1)-1
  change (if i < c.p n * L c n then (X c n).bit (i % L c n)
          else (Y c n).bit (i - c.p n * L c n)) = _
  have := Ls c n
  rw [if_neg (by dsimp [i]; omega), show i - c.p n*L c n = M c n - 1 by
    dsimp [i]; omega, (yClose c n).2.1]

theorem defect (n : Nat) : word c (L c (n+1)-1-L c n) = false := by
  have := Lbig c n
  have := Mpos c n
  have := Mle c n
  have := grows c n
  have H := Nat.succ_mul (c.p n - 1) (L c n)
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := two c n; omega : 1 ≤ c.p n)] at H
  have := Ls c n
  rw [modPrefix c n _ (by omega), show L c (n+1)-1-L c n =
    M c n-1+(c.p n-1)*L c n by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega), (yClose c n).2.2]

-- n denotes the level minus one in the definitions a,s,b,e,T.
def a : Nat → Nat
  | 0 => 1
  | n+1 => L c (n+1) + a n
def s : Nat → Nat
  | 0 => 0
  | n+1 => s n + M c (n+1)
def b (n : Nat) := L c (n+1) - s c n
def e (n : Nat) := L c n - s c n
def T (n : Nat) := L c (n+1) + (L c (n+1) - L c n - 1)

theorem aNext (n : Nat) : a c (n+1) = L c (n+1)+a c n := rfl
theorem sNext (n : Nat) : s c (n+1) = s c n + M c (n+1) := rfl
theorem aBounds (n : Nat) : 1 ≤ a c n ∧ a c n ≤ M c (n+1) := by
  induction n with
  | zero =>
    have := Mpos c 1
    change 1 ≤ 1 ∧ 1 ≤ M c 1
    omega
  | succ n ih =>
    have h := Nat.mul_le_mul_right (L c (n+1)) (c.pos (n+1))
    rw [Nat.one_mul] at h
    rw [aNext, Ms c (n+1)]
    omega

theorem sSmall (n : Nat) : s c n < L c n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := diff c n
    rw [sNext]
    omega

theorem eNext (n : Nat) :
    e c (n+1) = e c n + (c.p n-c.q n-1)*L c n := by
  have := sSmall c n
  have := diff c n
  have := c.lt n
  have eq : c.p n = (c.p n-c.q n-1)+c.q n+1 := by omega
  have prod := congrArg (fun z => z*L c n) eq
  dsimp only at prod
  rw [Nat.succ_mul, Nat.add_mul] at prod
  unfold e
  rw [sNext, Ls, Ms]
  omega

theorem bNext (n : Nat) :
    b c (n+1) = b c n + (c.p (n+1)-1)*L c (n+1) := by
  have := sSmall c n
  have := grows c n
  have := two c (n+1)
  have H := Nat.succ_mul (c.p (n+1)-1) (L c (n+1))
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ c.p (n+1))] at H
  unfold b
  rw [sNext, Ls c (n+1)]
  omega


-- The common suffix needs its own argument. In the first part of the suffix
-- use the old match, and in the remaining M letters use the preceding period
-- everywhere except for the last bits, both of which are 1.
theorem suffixMatch (n : Nat) :
    Same (word c) (e c n) (b c n) (s c n) := by
  induction n with
  | zero =>
    intro i hi
    change i < 0 at hi
    omega
  | succ n old =>
    have hs := sSmall c n
    have hs' := sSmall c (n+1)
    have hL := grows c n
    have hL' := grows c (n+1)
    have hm := Mpos c (n+1)
    have hd := diff c n
    have hn := sNext c n
    have he := eNext c n
    have hb := bNext c n
    have el : e c n + s c n = L c n := by unfold e; omega
    have bl : b c n + s c n = L c (n+1) := by unfold b; omega
    have el' : e c (n+1) + s c (n+1) = L c (n+1) := by unfold e; omega
    have bl' : b c (n+1) + s c (n+1) = L c (n+1+1) := by unfold b; omega
    intro i hi
    by_cases small : i < s c n
    · have h1 := (per c n).jump (r := e c n) (k := s c n)
        (c.p n-c.q n-1) (by omega)
      have h2 := (per c (n+1)).jump (r := b c n) (k := s c n)
        (c.p (n+1)-1) (by omega)
      rw [he,hb]
      exact ((h1.symm.trans old).trans h2) i small
    by_cases last : i+1 = s c (n+1)
    · rw [show e c (n+1)+i = L c (n+1)-1 by omega,
          show b c (n+1)+i = L c (n+1+1)-1 by omega, lastOne, lastOne]
    have hmul : L c (n+1) = (c.p n-c.q n)*L c n + M c (n+1) := by
      have := c.lt n
      rw [Ls, Ms, Nat.sub_mul]
      have := Nat.mul_le_mul_right (L c n) (Nat.le_of_lt (c.lt n))
      omega
    have hnxt := Ls c (n+1)
    have h1 := (per c n).jump (r := i-s c n) (k := 1) (c.p n-c.q n) (by omega)
    have h2 := (per c (n+1)).jump (r := i-s c n) (k := 1) (c.p (n+1)) (by omega)
    have H := (h1.symm.trans h2) 0 (by decide)
    rwa [show i-s c n + (c.p n-c.q n)*L c n + 0 = e c (n+1)+i by omega,
         show i-s c n + c.p (n+1)*L c (n+1) + 0 = b c (n+1)+i by omega] at H

theorem bridge (n : Nat) :
    Same (word c) (e c n) (b c n) (L c (n+1)-1-e c n) := by
  have hs := sSmall c n
  have hL := grows c n
  have hL' := grows c (n+1)
  have he : e c n + s c n = L c n := by unfold e; omega
  have hb : b c n + s c n = L c (n+1) := by unfold b; omega
  intro i hi
  by_cases small : i < s c n
  · exact suffixMatch c n i small
  have h1 := per c n (i-s c n) (by omega)
  have h2 := per c (n+1) (i-s c n) (by omega)
  rw [show e c n+i = i-s c n+L c n by omega,
      show b c n+i = i-s c n+L c (n+1) by omega]
  exact h1.symm.trans h2


-- Any factor missed by the early right mark embeds into X_n with the last
-- letter removed. This is the backwards use of the shared copy.
theorem earlyExtend {l N a b e : Nat}
    (hl : 0 < l) (hg : 2*l < N) (he : e ≤ l) (hb : b+l = N+e)
    (key : Same x e b (N-1-e))
    (hper : Period x m N) (hm : N ≤ m) (ht : m ≤ N+(N-l-1))
    (prior : Covers x (N-1) a b) : Covers x m a b := by
  intro r k hk hr
  obtain ⟨j,hj,hjm,hS⟩ := hper.first (by omega) hr
  have usePrior (t : Nat) (h : Same x r t k) (hle : t+k ≤ N-1) :
      ∃ v, v+k ≤ m ∧ Same x r v k ∧ (Hit v k a ∨ Hit v k b) := by
    obtain ⟨v,hv,hs,hh⟩ := prior t k hk hle
    exact ⟨v, by omega, h.trans hs, hh⟩
  by_cases short : j+k ≤ N-1
  · exact usePrior j hS short
  by_cases hit : j < b
  · exact ⟨j,hjm,hS,Or.inr (by unfold Hit; omega)⟩
  exact usePrior (j-b+e)
    (hS.trans (key.symm.inside (by omega) (by omega) (by omega))) (by omega)

-- Conversely, occurrences at l either already meet e or transfer to N.
theorem lateExtend {l N e : Nat} (i : Nat)
    (hl : 0 < l) (hg : 2*l < N) (he : e ≤ l) (room : e+i*l+l ≤ N)
    (key : Same x e (N-l+e) (N-1-e))
    (hp : Period x (N-1) l) (hper : Period x m N)
    (ht : N+(N-l-1) ≤ m) (prior : Covers x (N-1) e l) :
    Covers x m (e+i*l) N := by
  intro r k hk hr
  obtain ⟨j,hj,hjm,hS⟩ := hper.first (by omega) hr
  by_cases big : N ≤ j+k
  · exact ⟨j,hjm,hS,Or.inr ⟨hj,big⟩⟩
  obtain ⟨v,hv,hs,hh⟩ := prior j k hk (by omega)
  by_cases hit : Hit v k e
  · obtain ⟨w,hw,sw,wh⟩ := hp.move i (by omega) hv hit
    exact ⟨w,by omega,hS.trans (hs.trans sw),Or.inl wh⟩
  have h := hh.resolve_left hit
  unfold Hit at h hit
  refine ⟨v+(N-l), by omega, hS.trans (hs.trans ?_), Or.inr (by unfold Hit; omega)⟩
  exact key.inside (by omega) (by omega) (by omega)

-- The previous early range reaches a-1. Thus we can cover a short factor
-- at that level first and shift according to which mark the occurrence meets.
theorem earlyCore {l N a b p : Nat}
    (hl : 0 < l) (ha : 1 ≤ a) (hp : 2 ≤ p) (hspace : p*l+a ≤ N)
    (periodic : Period x (N-1) l) (old : Covers x (l+a-1) a b) :
    Covers x (N-1) (l+a) (b+(p-1)*l) := by
  have P := Nat.succ_mul (p-1) l
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)] at P
  have Q := Nat.mul_le_mul_right l hp
  intro r k hk hr
  obtain ⟨j,hj,hjm,hS⟩ := periodic.first hl hr
  by_cases big : l+a ≤ j+k
  · exact ⟨j,hjm,hS,Or.inl (by unfold Hit; omega)⟩
  obtain ⟨t,ht,hs,hh⟩ := old j k hk (by omega)
  rcases hh with h|h
  · unfold Hit at h
    refine ⟨t+l, by omega, hS.trans (hs.trans ?_), Or.inl (by unfold Hit; omega)⟩
    have H := periodic.jump (r := t) (k := k) 1 (by rw [Nat.one_mul]; omega)
    simpa using H
  · unfold Hit at h
    exact ⟨t+(p-1)*l, by omega, hS.trans (hs.trans (periodic.jump _ (by omega))),
           Or.inr (by unfold Hit; omega)⟩

theorem monoPeriod {N : Nat} (h : Period x N d) (le : m ≤ N) : Period x m d :=
  fun i hi => h i (by omega)

theorem letterCore {b : Nat} (h : Period x m 1) : Covers x m 1 b := by
  intro r k hk hr
  obtain ⟨j,hj,hjm,hS⟩ := h.first (by decide) hr
  exact ⟨j,hjm,hS,Or.inl (by unfold Hit; omega)⟩


def Early (n : Nat) : Prop := ∀ m, L c (n+1) ≤ m → m ≤ T c n →
    Covers (word c) m (a c n) (b c n)
def Late (n : Nat) : Prop := ∀ m, T c n ≤ m → m < L c (n+1+1) →
    ∀ i, i+2 ≤ c.p n → Covers (word c) m (e c n+i*L c n) (L c (n+1))

theorem markBounds (n : Nat) :
    1 ≤ e c n ∧ e c n ≤ L c n ∧ b c n + L c n = L c (n+1) + e c n ∧
    1 ≤ a c n ∧ a c n < b c n ∧ b c n ≤ L c (n+1) := by
  have := aBounds c n
  have := sSmall c n
  have := grows c n
  have := diff c n
  unfold e b
  omega

theorem roomFor (n i : Nat) (hi : i+2 ≤ c.p n) :
    e c n + i*L c n + L c n ≤ L c (n+1) := by
  have := markBounds c n
  have H := Nat.mul_le_mul_right (L c n) hi
  rw [Nat.add_mul] at H
  rw [Ls]
  omega

theorem early (n : Nat) : Early c n := by
  induction n with
  | zero =>
    intro m low high
    unfold T at high
    have := grows c 0
    have := grows c (0+1)
    have := markBounds c 0
    refine earlyExtend (l := L c 0) (e := e c 0) (N := L c (0+1))
      (Lbig c 0) (grows c 0) (by omega) (by omega) (bridge c 0)
      (monoPeriod (per c (0+1)) (by omega)) low high ?_
    exact letterCore (per c 0)
  | succ n ih =>
    intro m low high
    unfold T at high
    have := grows c (n+1)
    have := grows c (n+1+1)
    have := markBounds c (n+1)
    refine earlyExtend (l := L c (n+1)) (e := e c (n+1)) (N := L c (n+1+1))
      (by omega) (grows c (n+1)) (by omega) (by omega) (bridge c (n+1))
      (monoPeriod (per c (n+1+1)) (by omega)) low high ?_
    rw [aNext, bNext]
    have := aBounds c n
    have := diff c n
    refine earlyCore (by omega) (by omega) (two c (n+1))
      (by rw [Ls c (n+1)]; omega) (per c (n+1)) ?_
    exact ih _ (by omega) (by unfold T; omega)

theorem lateStep (n : Nat)
    (prior : Covers (word c) (L c (n+1)-1) (e c n) (L c n)) : Late c n := by
  intro m ht hm i hi
  have hkey := bridge c n
  have hb := markBounds c n
  have hg := grows c n
  rw [show b c n = L c (n+1)-L c n+e c n by omega] at hkey
  exact lateExtend i (by omega) hg hb.2.1 (roomFor c n i hi) hkey (per c n)
    (monoPeriod (per c (n+1)) (by omega)) ht prior

theorem late (n : Nat) : Late c n := by
  induction n with
  | zero => exact lateStep c 0 (letterCore (per c 0))
  | succ n ih =>
    apply lateStep
    rw [eNext]
    have := grows c (n+1)
    have := c.lt n
    have := c.pos n
    exact ih _ (by unfold T; omega) (by omega) _ (by omega)

theorem isPair {a b : Nat} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m)
    (h : Covers x m a b) : Attractor x m [a,b] := by
  constructor
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    omega
  · intro r k hk hr
    obtain ⟨j,hj,hs,hh⟩ := h r k hk hr
    refine ⟨j,hj,hs,?_⟩
    rcases hh with h|h
    · exact ⟨a,by simp,h⟩
    · exact ⟨b,by simp,h⟩

theorem earlyPair (n m : Nat) (lo : L c (n+1) ≤ m) (hi : m ≤ T c n) :
    Attractor (word c) m [a c n,b c n] := by
  have := markBounds c n
  exact isPair (by omega) (by omega) (by omega) (early c n m lo hi)

theorem latePair (n m i : Nat) (lo : T c n ≤ m) (hi : m < L c (n+1+1))
    (ok : i+2 ≤ c.p n) :
    Attractor (word c) m [e c n+i*L c n,L c (n+1)] := by
  have := markBounds c n
  have := roomFor c n i ok
  have := late c n m lo hi i ok
  unfold T at lo
  exact isPair (by omega) (by omega) (by omega) this

theorem level (hm : L c 1 ≤ m) : ∃ n, L c (n+1) ≤ m ∧ m < L c (n+1+1) := by
  suffices H : ∀ j, m < L c (j+1) → ∃ n, L c (n+1) ≤ m ∧ m < L c (n+1+1) from
    H m (by have := Lbig c (m+1); omega)
  intro j
  induction j with
  | zero => intro h; exact False.elim (Nat.not_lt.mpr hm h)
  | succ j ih =>
    intro h
    by_cases hj : m < L c (j+1)
    · exact ih hj
    · exact ⟨j, by omega, h⟩

theorem letterWitness {marks : List Nat} (H : Attractor x m marks)
    (i : Nat) (hi : i < m) : ∃ z ∈ marks, x i = x (z-1) := by
  obtain ⟨t,_,hs,z,hz,h⟩ := H.2 i 1 (by decide) hi
  unfold Hit at h
  exact ⟨z,hz,by rw [show z-1=t by omega]; exact hs 0 (by decide)⟩

theorem lowerTwo (hm : L c 1 ≤ m) {marks : List Nat}
    (h : Attractor (word c) m marks) : 2 ≤ marks.length := by
  have := Lbig c 1
  obtain ⟨i,hi,xi⟩ := letterWitness h 0 (by omega)
  obtain ⟨j,hj,xj⟩ := letterWitness h (L c (0+1)-1) (by change L c 1 - 1 < m; omega)
  rw [zeroBit] at xi
  rw [lastOne] at xj
  cases marks with
  | nil => simp at hi
  | cons z zs =>
    cases zs with
    | nil =>
      simp only [List.mem_singleton] at hi hj
      rw [hi] at xi
      rw [hj] at xj
      exact Bool.noConfusion (xi.trans xj.symm)
    | cons w ws => simp

theorem minimumTwo (hm : L c 1 ≤ m) : Minimum (word c) m 2 := by
  refine ⟨?_,fun _ h => lowerTwo c hm h⟩
  obtain ⟨n,lo,hi⟩ := level c hm
  by_cases test : m ≤ T c n
  · exact ⟨_,earlyPair c n m lo test,rfl⟩
  · exact ⟨_,latePair c n m 0 (by omega) hi (two c n),rfl⟩

theorem minimumOne (hm : 1 ≤ m) (low : m < L c 1) : Minimum (word c) m 1 := by
  constructor
  · refine ⟨[1], ⟨by simpa using hm, ?_⟩, rfl⟩
    intro r k hk hr
    have h : Period (word c) m 1 := monoPeriod (per c 0) (by change m ≤ L c 1 - 1; omega)
    obtain ⟨t,ht,hs,hh⟩ := letterCore (b := 1) h r k hk hr
    exact ⟨t, ht, hs, 1, by simp, hh.elim id id⟩
  · intro marks h
    obtain ⟨z,hz,_⟩ := letterWitness h 0 hm
    cases marks with
    | nil => simp at hz
    | cons _ _ => simp

/-- All lengths for arbitrary, potentially nonperiodic directive sequences. -/
theorem allPrefixes (m : Nat) (hm : 0 < m) :
    Minimum (word c) m (if m ≤ c.p 0 then 1 else 2) := by
  have H : L c 1 = c.p 0 + 1 := by simp [Ls c 0]
  split
  · exact minimumOne c hm (by omega)
  · exact minimumTwo c (by omega)

theorem binaryParry (p q : Nat) (hq : 1 ≤ q) (hp : q < p) (m : Nat) (hm : 0 < m) :
    Minimum (word (constant p q hq hp)) m (if m ≤ p then 1 else 2) :=
  allPrefixes (constant p q hq hp) m hm


/- Sharpness for the two specified pairs. We use only the last defect of
   the previous block to rule out short periods, no primitivity theorem. -/
theorem noShort {l h : Nat} (hd : 0 < d) (hh : 0 < h) (hs : h+d < l)
    (perA : Period x (l-1) d) (one : x (l-1) = true) (zero : x (l-1-d) = false)
    (hp : Period x l h) : False := by
  have H := hp (l-1-h) (by omega)
  have G := hp (l-1-d-h) (by omega)
  have F := perA (l-1-d-h) (by omega)
  rw [show l-1-h+h = l-1 by omega,one] at H
  rw [show l-1-d-h+h = l-1-d by omega,zero] at G
  rw [show l-1-d-h+d = l-1-h by omega,H,G] at F
  contradiction

theorem uniqueBefore {l N e b j : Nat}
    (hd : 0 < d) (he : e+d < l) (hg : 2*l < N) (hb : b+l = N+e)
    (perA : Period x (l-1) d) (one : x (l-1) = true) (zero : x (l-1-d) = false)
    (perX : Period x (N-1) l) (oneX : x (N-1) = true) (zeroX : x (N-1-l) = false)
    (perXX : Period x (2*N) N) (hj : j < b)
    (matchU : Same x e j (N-1-e)) : j = e := by
  by_cases left : j ≤ e
  · by_cases neq : j = e
    · exact neq
    -- The two defect sites in A are already in the first occurrence of U.
    have H := matchU (l-1-e) (by omega)
    have G := matchU (l-1-d-e) (by omega)
    rw [show e+(l-1-e) = l-1 by omega,one] at H
    rw [show e+(l-1-d-e) = l-1-d by omega,zero] at G
    have F := perA (j+(l-1-d-e)) (by omega)
    rw [show j+(l-1-d-e)+d = j+(l-1-e) by omega, ← H, ← G] at F
    contradiction
  by_cases middle : j ≤ N-1-l
  · have H := matchU (N-1-j) (by omega)
    have G := matchU (N-1-l-j) (by omega)
    rw [show j+(N-1-j) = N-1 by omega,oneX] at H
    rw [show j+(N-1-l-j) = N-1-l by omega,zeroX] at G
    have F := perX (e+(N-1-l-j)) (by omega)
    rw [show e+(N-1-l-j)+l = e+(N-1-j) by omega,H,G] at F
    contradiction
  exfalso
  refine noShort (h := b-j) hd (by omega) (by omega) perA one zero ?_
  intro i hi
  have H := matchU (N-j+i) (by omega)
  rw [show e+(N-j+i) = i+(b-j)+l by omega, show j+(N-j+i) = i+N by omega] at H
  exact ((perXX i (by omega)).trans H.symm).trans (perX (i+(b-j)) (by omega)).symm

theorem firstTwo (n j : Nat) (hj : j < b c (n+1))
    (h : Same (word c) (e c (n+1)) j (L c (n+1+1)-1-e c (n+1))) :
    j = e c (n+1) := by
  have := markBounds c (n+1)
  have := Mlarge c n
  have := grows c (n+1+1)
  have := sSmall c (n+1)
  have := Lbig c n
  exact uniqueBefore (by omega : 0 < L c n)
    (by unfold e; rw [sNext] at *; omega) (grows c (n+1))
    (by omega : b c (n+1)+L c (n+1) = L c (n+1+1)+e c (n+1))
    (per c n) (lastOne c n) (defect c n) (per c (n+1)) (lastOne c (n+1))
    (defect c (n+1)) (monoPeriod (per c (n+1+1)) (by omega)) hj h

theorem lateFails (n m : Nat) (hm : L c (n+1+1) ≤ m) (ht : m < T c (n+1)) :
    ¬ Attractor (word c) m [e c (n+1), L c (n+1+1)] := by
  intro H
  unfold T at ht
  have := markBounds c (n+1)
  have := grows c (n+1)
  obtain ⟨j,hj,hs,z,hz,hit⟩ := H.2 (e c (n+1)) (L c (n+1+1)-1-e c (n+1))
    (by omega) (by omega)
  have eq := firstTwo c n j (by omega) hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  unfold Hit at hit
  omega

theorem earlyFails (n m : Nat) (ht : T c (n+1) < m) :
    ¬ Attractor (word c) m [a c (n+1),b c (n+1)] := by
  intro H
  have h := markBounds c (n+1)
  have hg := grows c (n+1)
  have hp := grows c (n+1+1)
  let len := L c (n+1+1)-1-e c (n+1)
  have eq : b c (n+1)+len = T c (n+1) := by unfold T len; omega
  obtain ⟨j,hj,hs,z,hz,hit⟩ := H.2 (b c (n+1)) (len+1) (by omega) (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  unfold Hit at hit
  have hm : Same (word c) (b c (n+1)) j len := fun i hi => hs i (by omega)
  have je := firstTwo c n j (by omega) ((bridge c (n+1)).trans hm)
  have one := lastOne c (n+1)
  have zero := defect c (n+1)
  have last := hs len (by omega)
  rw [eq,show j+len = L c (n+1+1)-1 by unfold len; omega,one] at last
  have he : T c (n+1) =
      L c (n+1+1)-1-L c (n+1)+L c (n+1+1) := by unfold T; omega
  have H' := per c (n+1+1) (L c (n+1+1)-1-L c (n+1)) (by omega)
  rw [← he, last, zero] at H'
  contradiction


/-- Only the displayed pairs are being compared. Other optimal pairs may span T. -/
theorem onlyOverlap (n m : Nat) (lo : L c (n+1+1) ≤ m) (hi : m < L c (n+1+1+1)) :
    (Attractor (word c) m [a c (n+1), b c (n+1)] ∧
     Attractor (word c) m [e c (n+1), L c (n+1+1)]) ↔ m = T c (n+1) := by
  constructor
  · rintro ⟨he,hl⟩
    have H₁ : ¬ T c (n+1) < m := fun h => earlyFails c n m h he
    have H₂ : ¬ m < T c (n+1) := fun h => lateFails c n m lo h hl
    omega
  · intro hm
    refine ⟨earlyPair c (n+1) m lo (by omega),?_⟩
    simpa using latePair c (n+1) m 0 (by omega) hi (two c (n+1))

/- Literal finite-list substitutions, independent of the indexed block model.
   false = 0, true = 1. This section checks the interpretation of the model. -/
def substitution (p q : Nat) (letter : Bool) : List Bool :=
  List.replicate (if letter then q else p) false ++ [true]

def expand : Nat → Bool → List Bool
  | 0, z => [z]
  | n+1, z => (substitution (c.p n) (c.q n) z).flatMap (expand n)

def Realizes (A : Word) (w : List Bool) : Prop :=
  w.length = A.len ∧ ∀ i, i < A.len → w[i]? = some (A.bit i)

theorem realizeStep {A B : Word} {f : Bool → List Bool}
    (hA : Realizes A (f false)) (hB : Realizes B (f true)) (p : Nat) :
    Realizes (repEnd A p B) ((List.replicate p false ++ [true]).flatMap f) := by
  induction p with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.flatMap_singleton]
    simpa [Realizes,repEnd] using hB
  | succ p ih =>
    rw [List.replicate_succ,List.cons_append,List.flatMap_cons]
    obtain ⟨len, h⟩ := ih
    obtain ⟨la, ha⟩ := hA
    change _ = p*A.len+B.len at len
    constructor
    · simp only [List.length_append,la,len,repEnd,Nat.succ_mul]
      omega
    · intro i hi
      simp only [repEnd,Nat.succ_mul] at hi ⊢
      by_cases small : i < A.len
      · rw [List.getElem?_append_left (by omega), ha i small,
            if_pos (by omega), Nat.mod_eq_of_lt small]
      · rw [List.getElem?_append_right (by omega),la,h (i-A.len)
              (by simp only [repEnd]; omega)]
        simp only [repEnd]
        rw [Nat.mod_eq_sub_mod (show i ≥ A.len by omega)]
        by_cases sh : i < p*A.len+A.len
        · rw [if_pos (by omega : i-A.len < p*A.len), if_pos sh]
        · rw [if_neg (by omega : ¬ i-A.len < p*A.len), if_neg sh,
              show i-A.len-p*A.len = i-(p*A.len+A.len) by omega]

theorem literalBlocks (n : Nat) :
    Realizes (X c n) (expand c n false) ∧ Realizes (Y c n) (expand c n true) := by
  induction n with
  | zero =>
    constructor
    · refine ⟨rfl, ?_⟩
      intro i hi
      change i < 1 at hi
      rw [show i = 0 by omega]
      rfl
    · refine ⟨rfl, ?_⟩
      intro i hi
      change i < 1 at hi
      rw [show i = 0 by omega]
      rfl
  | succ n ih =>
    exact ⟨realizeStep ih.1 ih.2 (c.p n),realizeStep ih.1 ih.2 (c.q n)⟩

theorem limitPrefix (n i : Nat) (hi : i < L c n) :
    (expand c n false)[i]? = some (word c i) := by
  rw [atX c hi]
  exact (literalBlocks c n).1.2 i hi

def iterateWord (p q : Nat) : Nat → List Bool → List Bool
  | 0, w => w
  | n+1, w => iterateWord p q n (w.flatMap (substitution p q))

theorem iterateEq (p q : Nat) (hq : 1 ≤ q) (hp : q < p) (n : Nat) (w : List Bool) :
    iterateWord p q n w = w.flatMap (expand (constant p q hq hp) n) := by
  induction n generalizing w with
  | zero =>
    induction w with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.flatMap_cons, ← ih]
      rfl
  | succ n ih =>
    rw [iterateWord, ih, List.flatMap_assoc]
    rfl

/-- Literal iterates of 0 are prefixes, with no unspecified out-of-range value. -/
theorem parryLimit (p q : Nat) (hq : 1 ≤ q) (hp : q < p) (n : Nat) :
    (iterateWord p q n [false]).length = L (constant p q hq hp) n ∧
    ∀ i, i < (iterateWord p q n [false]).length →
      (iterateWord p q n [false])[i]? = some (word (constant p q hq hp) i) := by
  rw [iterateEq p q hq hp, List.flatMap_singleton]
  have len : (expand (constant p q hq hp) n false).length =
      L (constant p q hq hp) n := (literalBlocks _ n).1.1
  rw [len]
  exact ⟨rfl, limitPrefix _ n⟩

/-- Statement directly for the limit of ordinary literal substitutions. -/
theorem substitutionTheorem (p q : Nat) (hq : 1 ≤ q) (hp : q < p)
    (m : Nat) (hm : 0 < m) :
    Minimum (fun i => ((iterateWord p q i [false])[i]?).getD false) m
      (if m ≤ p then 1 else 2) := by
  have E : (fun i => ((iterateWord p q i [false])[i]?).getD false) =
      word (constant p q hq hp) := by
    funext i
    have H := parryLimit p q hq hp i
    rw [H.2 i (by rw [H.1]; exact Lbig _ i)]
    rfl
  rw [E]
  exact binaryParry p q hq hp m hm

end Parry
