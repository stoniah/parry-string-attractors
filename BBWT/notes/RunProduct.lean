import Std

/-! Arithmetic and word identities for run-product.md. The binary encoding
    and the lexicographic classification of suffixes are proved in the note. -/
namespace BBWTRunProduct

def bit (x : Bool) : Nat := if x then 1 else 0
def edge (x y : Bool) : Nat := if x = y then 0 else 1

def walk (prev : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs => edge prev x + walk x xs

def changes : List Bool → Nat
  | [] => 0
  | x :: xs => walk x xs

theorem joinBounds (a b : List Bool) :
    changes a + changes b ≤ changes (a ++ b) ∧
    changes (a ++ b) ≤ changes a + changes b + 1 := by
  induction a with
  | nil => simp [changes]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => simp [changes]
      | cons y ys =>
        simp only [changes, List.cons_append, List.nil_append, walk, edge]
        split <;> omega
    | cons y ys =>
      simp only [List.cons_append, changes, walk] at ih ⊢
      omega

/-- Each inserted block contributes its internal changes, up to [-1,2]. -/
inductive Insert (base : List Bool) : List Bool → Nat → Nat → Prop
  | start : Insert base base 0 0
  | step {l r : List Bool} {n s : Nat} (block : List Bool)
      (h : Insert base (l ++ r) n s) :
      Insert base (l ++ block ++ r) (n+1) (s+changes block)

theorem noise {base out : List Bool} {n s : Nat} (h : Insert base out n s) :
    changes base + s ≤ changes out + n ∧
    changes out ≤ changes base + s + 2*n := by
  induction h with
  | start => simp
  | @step l r n s block _ ih =>
    have := joinBounds l r
    have := joinBounds l block
    have := joinBounds (l ++ block) r
    omega

def flip (t x : Bool) := if t then !x else x

theorem flipWalk (t y : Bool) (xs : List Bool) :
    walk (flip t y) (xs.map (flip t)) = walk y xs := by
  induction xs generalizing y with
  | nil => simp [walk]
  | cons x xs ih =>
    rw [List.map_cons, walk, walk, ih]
    have h : edge (flip t y) (flip t x) = edge y x := by
      cases t <;> cases x <;> cases y <;> decide
    rw [h]

theorem splitWalk (x y : Bool) (mid tail : List Bool) :
    walk x (mid ++ y :: tail) = walk x (mid ++ [y]) + walk y tail := by
  induction mid generalizing x with
  | nil => simp [walk]
  | cons z zs ih => simp [walk, ih, Nat.add_assoc]

structure Column where
  left : List Bool
  x : Bool
  y : Bool
  right : List Bool
  deriving DecidableEq

/-- Each column begins with 1 and ends with the flipped 1.
    The two selected entries touch at the middle. -/
def body (t : Bool) : List Column → List Bool
  | [] => []
  | c :: cs => true :: (c.left ++ c.x :: flip t c.y ::
      (c.right.map (flip t) ++ flip t true :: body t cs))

def ones (f : Column → Bool) : List Column → Nat
  | [] => 0
  | c :: cs => bit (f c) + ones f cs

def dot (cs : List Column) := ones (fun c => c.x && c.y) cs

theorem columnStep (t : Bool) (c : Column) (cs : List Column) :
    changes (body t (c :: cs)) =
      walk true (c.left ++ [c.x]) + edge c.x (flip t c.y) +
      walk c.y (c.right ++ [true]) + walk (flip t true) (body t cs) := by
  rw [body, changes, splitWalk, walk, splitWalk (flip t c.y) (flip t true)]
  have h := flipWalk t c.y (c.right ++ [true])
  rw [List.map_append, List.map_cons, List.map_nil] at h
  rw [h]
  omega

theorem anchor (cs : List Column) (hne : cs ≠ []) :
    changes (body true cs) + 1 + 2*ones Column.x cs + 2*ones Column.y cs =
      changes (body false cs) + 2*cs.length + 4*dot cs := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    have bridge : edge c.x (flip true c.y) + 1 + 2*bit c.x + 2*bit c.y =
        edge c.x (flip false c.y) + 2 + 4*bit (c.x && c.y) := by
      cases c.x <;> cases c.y <;> decide
    have tail (t : Bool) : walk (flip t true) (body t cs) =
        changes (body t cs) + if cs = [] then 0 else bit t := by
      cases cs with
      | nil => simp [body, walk, changes]
      | cons a rest =>
        simp only [body, changes, walk, List.cons_ne_nil, if_false]
        cases t <;> simp [flip, edge, bit, Nat.add_comm]
    rw [columnStep, columnStep, tail, tail, List.length_cons]
    unfold dot at *
    rw [ones, ones, ones]
    by_cases h : cs = []
    · subst cs
      simp only [ones, body, changes, List.length_nil, if_true]
      omega
    · have hp := ih h
      simp only [h, if_false, show bit true = 1 by rfl, show bit false = 0 by rfl]
      omega

/-- Removing at most 31 groups from each transform leaves the same residual
    under the hypotheses. Equal auxiliary costs cancel between the variants. -/
theorem difference {z a b : List Bool} {aux ca cb : Nat}
    (h0 : Insert z a 31 (aux+ca)) (h1 : Insert z b 31 (aux+cb)) :
    changes b + ca ≤ changes a + cb + 93 ∧
    changes a + cb ≤ changes b + ca + 93 := by
  have := noise h0
  have := noise h1
  omega

/-- The extra +1 correction is already included in the observed numerator.
    For 64 copies both oracle answers may err by up to 17. -/
theorem recover64 (v p e f : Int) (h : -93 ≤ v-256*p ∧ v-256*p ≤ 93)
    (he : -17 ≤ e ∧ e ≤ 17) (hf : -17 ≤ f ∧ f ≤ 17) :
    (v+e-f+128)/256 = p := by omega

#print axioms noise
#print axioms anchor
#print axioms difference
#print axioms recover64
end BBWTRunProduct
