import BBWT.Inversion

/-! A finite obstruction to two-step ternary lexicographic descent.
    All candidate transforms, including inverses, are checked against
    the existing cycle theorem. No correctness assumption on the guesses. -/
namespace LinearBBWT.Descent
set_option autoImplicit false

abbrev Album := List (Nat × Word)

def sequence : Album → Word
  | [] => []
  | (m, t) :: r => (t ++ [m]) ++ sequence r

def valid (L : Word) : Album → Bool
  | [] => true
  | (m, t) :: r =>
    ((m :: t).map (lf L) == t ++ [m]) &&
    (t ++ sequence r).all (fun i => m < i) && valid L r

theorem valid_sound (L : Word) (a : Album) (h : valid L a) :
    Book (lf L) (· < ·) (sequence a) := by
  induction a with
  | nil => exact .empty
  | cons p r ih =>
    obtain ⟨m,t⟩ := p
    simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
    exact .more h.1.1 h.1.2 (ih h.2)

-- The following guesses need only succeed on the finite test set.
def follow (L : Word) (m : Nat) : Nat → Nat → Word
  | 0, _ => []
  | fuel+1, i => if i = m then [] else i :: follow L m fuel (lf L i)

def build (L : Word) : Nat → Word → Album
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, m :: r =>
    let t := follow L m L.length (lf L m)
    (m,t) :: build L fuel (r.filter (fun x => !t.contains x))

def certificate (L w : Word) (F : Word) (a : Album) : Bool :=
  decide (Ordered F) && decide (F.Perm L) &&
  decide ((sequence a).Perm (List.range L.length)) &&
  valid L a && ((sequence a).reverse.map (value F) == w)

theorem cert_sound (L w F : Word) (a : Album) (h : certificate L w F a) :
    inverse L = w := by
  obtain ⟨G,t,c,e⟩ := decode L
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨o,p⟩,q⟩,v⟩,d⟩ := h
  have fg := List.Perm.eq_of_sorted (fun _ _ _ _ a b => Nat.le_antisymm a b) o c.sorted
    (p.trans c.col)
  have st := (valid_sound L a v).unique c.book (q.trans c.indices.symm)
  rw [← e,← st,← fg,d]

def put {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: put le x ys

def sorted {α : Type} (w : List α) (le : α → α → Bool) := w.foldr (put le) []

def sortedNat (w : Word) : Word := sorted w (fun x y => x ≤ y)

def verify (L w : Word) := certificate L w (sortedNat L) (build L L.length (List.range L.length))

theorem verify_sound (L w : Word) (h : verify L w) : inverse L = w :=
  cert_sound L w _ _ h

def backward (L : Word) : Word :=
  (sequence (build L L.length (List.range L.length))).reverse.map (value (sortedNat L))

def turn (w : Word) (i : Nat) := w.drop i ++ w.take i

def factors : Nat → Word → List Word
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, w =>
    let v := (List.range w.length).foldl (fun u i => if w.drop i < u then w.drop i else u) w
    v :: factors fuel (w.take (w.length - v.length))

def forward (w : Word) : Word :=
  let rows := (factors w.length w).flatMap (fun f => (List.range f.length).map (turn f))
  (sorted rows (fun a b => decide (a ++ b ≤ b ++ a))).map (fun r => r.getLastD 0)


def spins (w : Word) := (List.range (w.length+1)).map (turn w)

theorem spin_mem (u v : Word) : v ++ u ∈ spins (u ++ v) := by
  apply List.mem_map.mpr
  exact ⟨u.length, by simp; omega, by rw [turn,List.drop_left,List.take_left]⟩

def test (x : Word) : Nat → Word → Bool
  | 0, w => (spins w).all fun y => decide (¬ y < x)
  | k+1, w => (spins w).all fun y =>
      let f := forward y
      let g := backward y
      decide (¬ y < x) && verify f y && verify y g && test x k f && test x k g

def Safe (x : Word) : Nat → Word → Prop
  | 0, w => ∀ u v, w = u ++ v → ¬ v ++ u < x
  | k+1, w => ∀ u v, w = u ++ v →
      ¬ v ++ u < x ∧ Safe x k (bbwt (v ++ u)) ∧ Safe x k (inverse (v ++ u))

theorem test_sound (x : Word) (k : Nat) (w : Word) (h : test x k w) : Safe x k w := by
  induction k generalizing w with
  | zero =>
    rw [Safe]; intro u v e; subst w
    rw [test] at h
    exact of_decide_eq_true (List.all_eq_true.mp h _ (spin_mem u v))
  | succ k ih =>
    rw [Safe]; intro u v e; subst w
    rw [test] at h
    have d := List.all_eq_true.mp h _ (spin_mem u v)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨l,a⟩,b⟩,f⟩,g⟩ := d
    have ef : bbwt (v ++ u) = forward (v ++ u) :=
      (congrArg bbwt (verify_sound _ _ a)).symm.trans (rightInverse _)
    rw [ef,verify_sound _ _ b]
    exact ⟨l,ih _ f,ih _ g⟩

theorem transfer {P : Word → Prop} {u v : Word}
    (h : ∀ a b, u ++ v = a ++ b → P (b ++ a)) :
    ∀ a b, v ++ u = a ++ b → P (b ++ a) := by
  intro a b e
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
  · simpa [List.append_assoc] using h t (b ++ v) (by simp)
  · simpa [List.append_assoc] using h (u ++ a) t (by simp)

theorem Safe.rotate {x u v : Word} {k : Nat} (h : Safe x k (u ++ v)) :
    Safe x k (v ++ u) := by
  cases k with
  | zero =>
    rw [Safe] at h ⊢
    exact transfer (u := u) (v := v) (P := fun y => ¬ y < x) h
  | succ k =>
    rw [Safe] at h ⊢
    exact transfer (u := u) (v := v)
      (P := fun y => ¬ y < x ∧ Safe x k (bbwt y) ∧ Safe x k (inverse y)) h

theorem Safe.bound {x w : Word} {k : Nat} (h : Safe x k w) : ¬ w < x := by
  cases k with
  | zero => rw [Safe] at h; simpa using h [] w rfl
  | succ k => rw [Safe] at h; simpa using (h [] w rfl).1

theorem Safe.walk {x w y : Word} {k m : Nat} (p : Path bbwt inverse w y m)
    (h : Safe x k w) (b : m ≤ k) : Safe x (k-m) y := by
  induction p generalizing k with
  | nil => exact h
  | rot u v => exact h.rotate
  | fwd w =>
    cases k with
    | zero => omega
    | succ k => rw [Safe] at h; simpa using (h [] w rfl).2.1
  | inv w =>
    cases k with
    | zero => omega
    | succ k => rw [Safe] at h; simpa using (h [] w rfl).2.2
  | @join u v y i j p q ih jh =>
    rw [← Nat.sub_sub]
    exact jh (ih h (by omega)) (by omega)

def witness : Word := List.replicate 14 0 ++ [1,1,1,2,1,2,2,2,2,1,2,1]

theorem checked : test witness 2 witness = true := by native_decide

theorem noDescent {y : Word} {m : Nat} (p : Path bbwt inverse witness y m)
    (b : m ≤ 2) : ¬ y < witness :=
  (Safe.walk p (test_sound _ _ _ checked) b).bound

-- Letter ranks a = 0, b = 1, c = 2.
def step1 : Word := List.replicate 14 0 ++ [1,2,1,2,1,2,1,2,1,2,2,1]
def step2 : Word := List.replicate 14 0 ++ [1,2,2,2,2,2,2,1,1,1,1,1]
def step3 : Word := List.replicate 14 0 ++ [1,1,1,1,1,2,2,2,2,2,2,1]

theorem cut (w : Word) (i : Nat) : Path bbwt inverse w (turn w i) 0 := by
  have p := Path.rot (B := bbwt) (I := inverse) (w.take i) (w.drop i)
  rwa [List.take_append_drop] at p

theorem once (w y : Word) (h : verify y (turn w 14)) :
    bbwt (turn w 14) = y :=
  (congrArg bbwt (verify_sound _ _ h)).symm.trans (rightInverse _)

theorem onePath (w y : Word) (h : bbwt (turn w 14) = y) :
    Path bbwt inverse w y 1 := by
  rw [← h]
  exact (cut w 14).join (.fwd _)

theorem three :
    (bbwt (turn witness 14) = step1 ∧ bbwt (turn step1 14) = step2 ∧
     bbwt (turn step2 14) = step3) ∧ Path bbwt inverse witness step3 3 ∧ step3 < witness := by
  have h₁ := once witness step1 (by decide +kernel)
  have h₂ := once step1 step2 (by decide +kernel)
  have h₃ := once step2 step3 (by decide +kernel)
  exact ⟨⟨h₁,h₂,h₃⟩,((onePath _ _ h₁).join (onePath _ _ h₂)).join (onePath _ _ h₃),
    by decide +kernel⟩

/-- The pattern in Corollary 1, with all rotations at least the input. -/
def Obstruction (x : Word) : Prop :=
  (∀ a b, x = a ++ b → ¬ b ++ a < x) ∧
  ∃ m i r : Nat, ∃ t : Word, m > 0 ∧ i > 0 ∧ r > 0 ∧
    (∀ a ∈ t, a = 1 ∨ a = 2) ∧ (t = [] ∨ t.getLast? = some 2) ∧
    x = List.replicate m 0 ++ List.replicate i 1 ++ [2] ++ t ++ List.replicate r 1

theorem obstruction : Obstruction witness := by
  have h := test_sound witness 0 witness (by decide +kernel)
  rw [Safe] at h
  exact ⟨h,14,3,1,[1,2,2,2,2,1,2],by decide,by decide,by decide,by decide,by decide,rfl⟩

theorem counterexample :
    ¬ (∀ w, Obstruction w → ∃ y m, Path bbwt inverse w y m ∧ m ≤ 2 ∧ y < w) := by
  intro conjecture
  obtain ⟨_,_,p,b,smaller⟩ := conjecture witness obstruction
  exact noDescent p b smaller

#print axioms test_sound
#print axioms obstruction
#print axioms three
#print axioms counterexample
end LinearBBWT.Descent
