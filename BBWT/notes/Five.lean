import BBWT.notes.Descent

/-! A five-call forward obstruction for four distinct exceptions.
    Both non-rotation constructors of Path refer to the same map here. -/
namespace LinearBBWT.Five
open Descent
set_option autoImplicit false
abbrev Walk (f : Word → Word) := Path f f

theorem split {f : Word → Word} {x y : Word} {m : Nat}
    (p : Walk f x y m) (t : Nat) (ht : t ≤ m) :
    ∃ z, Walk f x z t ∧ Walk f z y (m-t) := by
  induction p generalizing t with
  | @join a b c i j p q ih jh =>
    by_cases h : t ≤ i
    · obtain ⟨z, r, s⟩ := ih t h
      rw [show i+j-t = i-t+j by omega]
      exact ⟨z, r, s.join q⟩
    · obtain ⟨z, r, s⟩ := jh (t-i) (by omega)
      have e : Walk f a z (i+(t-i)) := p.join r
      rw [show i+(t-i) = t by omega] at e
      rw [show i+j-t = j-(t-i) by omega]
      exact ⟨z, e, s⟩
  | nil w =>
    have : t = 0 := by omega
    subst t
    exact ⟨w, .nil _, .nil _⟩
  | rot u v =>
    have : t = 0 := by omega
    subst t
    exact ⟨u++v, .nil _, .rot _ _⟩
  | fwd w | inv w =>
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact ⟨w, .nil _, .fwd _⟩
    · exact ⟨f w, .fwd _, .nil _⟩

theorem reverse {x y : Word} {m : Nat} (p : Walk bbwt x y m) :
    Walk inverse y x m := by
  induction p with
  | nil => exact .nil _
  | rot => exact .rot _ _
  | fwd w | inv w =>
    have h : Walk inverse (bbwt w) (inverse (bbwt w)) 1 := .fwd _
    rwa [leftInverse] at h
  | join _ _ ih jh => rw [Nat.add_comm]; exact jh.join ih

def Visit (f : Word → Word) (P : Word → Prop) : Nat → Word → Prop
  | 0, w => ∀ a b, w = a ++ b → P (b ++ a)
  | k+1, w => ∀ a b, w = a ++ b → P (b ++ a) ∧ Visit f P k (f (b ++ a))

variable {f : Word → Word} {P : Word → Prop} {x y : Word} {k m : Nat}

theorem Visit.walk (p : Walk f x y m) (h : Visit f P k x) (le : m ≤ k) :
    Visit f P (k-m) y := by
  induction p generalizing k with
  | nil => exact h
  | rot u v =>
    rw [Nat.sub_zero]
    cases k with
    | zero => rw [Visit] at h ⊢; exact transfer h
    | succ k =>
      rw [Visit] at h ⊢
      exact transfer (P := fun w => P w ∧ Visit f P k (f w)) h
  | fwd w | inv w =>
    cases k with
    | zero => omega
    | succ k => rw [Visit] at h; simpa using (h [] w rfl).2
  | join _ _ ih jh =>
    rw [← Nat.sub_sub]
    exact jh (ih h (by omega)) (by omega)

theorem Visit.here (h : Visit f P k x) : P x := by
  cases k with
  | zero => rw [Visit] at h; simpa using h [] x rfl
  | succ k => rw [Visit] at h; simpa using (h [] x rfl).1

def collect : Nat → Word → List Word
  | 0, w => [w]
  | j+1, w => w :: (spins w).flatMap (fun t => collect j (backward t))

def validBack : Nat → Word → Bool
  | 0, _ => true
  | j+1, w => (spins w).all fun t => verify t (backward t) && validBack j (backward t)

def seen (ws : List Word) (w : Word) : Prop :=
  ∃ a b, w = a ++ b ∧ b ++ a ∈ ws

theorem cover (ws : List Word) (h : validBack k x) (sub : collect k x ⊆ ws) :
    Visit inverse (seen ws) k x := by
  induction k generalizing x with
  | zero =>
    rw [Visit]
    intro a b e
    subst x
    exact ⟨b, a, rfl, sub (by simp [collect])⟩
  | succ k ih =>
    rw [Visit]
    intro a b e
    subst x
    refine ⟨⟨b, a, rfl, sub (by simp [collect])⟩, ?_⟩
    rw [validBack] at h
    have d := List.all_eq_true.mp h _ (spin_mem a b)
    simp only [Bool.and_eq_true] at d
    rw [verify_sound _ _ d.1]
    apply ih d.2
    intro w hw
    apply sub
    rw [collect]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, spin_mem a b, hw⟩)

def avoid (ws : List Word) : Nat → Word → Bool
  | 0, w => (spins w).all fun t => !ws.contains t
  | j+1, w => (spins w).all fun t =>
      !ws.contains t && verify (forward t) t && avoid ws j (forward t)

theorem avoid_sound (ws : List Word) (h : avoid ws k x) :
    Visit bbwt (fun w => w ∉ ws) k x := by
  induction k generalizing x with
  | zero =>
    rw [Visit]; intro a b e; subst x
    rw [avoid] at h
    simpa using List.all_eq_true.mp h _ (spin_mem a b)
  | succ k ih =>
    rw [Visit]; intro a b e; subst x
    rw [avoid] at h
    have d := List.all_eq_true.mp h _ (spin_mem a b)
    simp only [Bool.and_eq_true] at d
    have e : bbwt (b++a) = forward (b++a) :=
      (congrArg bbwt (verify_sound _ _ d.1.2)).symm.trans (rightInverse _)
    rw [e]
    exact ⟨by simpa using d.1.1, ih d.2⟩

def source : Word := [0] ++ List.replicate 12 1 ++ [3,4,1,2] ++ List.replicate 10 1
def goal : Word := [0,1,4,1,3,1,1,1,2] ++ List.replicate 18 1

theorem checked : validBack 2 goal && avoid (collect 2 goal) 2 source := by native_decide

theorem obstruction (p : Walk bbwt source goal m) : 5 ≤ m := by
  apply Classical.byContradiction
  intro h
  obtain ⟨z, l, r⟩ := split p (min m 2) (by omega)
  have checks := checked
  simp only [Bool.and_eq_true] at checks
  obtain ⟨back, front⟩ := checks
  have b := cover (collect 2 goal) back (fun _ hw => hw)
  obtain ⟨a, c, e, mem⟩ := (Visit.walk (reverse r) b (by omega)).here
  have rot : Walk bbwt z (c ++ a) 0 := by rw [e]; exact .rot _ _
  have t := Visit.walk (l.join rot) (avoid_sound _ front) (by omega)
  exact t.here mem

def moves : List (Nat × Nat) := [(0,11),(2,1),(7,24),(12,10),(19,18)]

def run : List (Nat × Nat) → Word → Word → Bool
  | [], w, z => w == z
  | (i,j)::r, w, z =>
    let t := turn w i
    let u := forward t
    verify u t && run r (turn u j) z

theorem spin (w : Word) (i : Nat) : Walk bbwt w (turn w i) 0 := by
  have h := Path.rot (B := bbwt) (I := bbwt) (w.take i) (w.drop i)
  rwa [List.take_append_drop] at h

theorem replay (s : List (Nat × Nat)) (h : run s x y) :
    Walk bbwt x y s.length := by
  induction s generalizing x with
  | nil =>
    simp [run] at h
    subst y
    exact .nil _
  | cons p r ih =>
    obtain ⟨i,j⟩ := p
    rw [run] at h
    have d := h
    simp only [Bool.and_eq_true] at d
    have e : bbwt (turn x i) = forward (turn x i) :=
      (congrArg bbwt (verify_sound _ _ d.1)).symm.trans (rightInverse _)
    have a : Walk bbwt (turn x i) (forward (turn x i)) 1 := e ▸ Path.fwd _
    have b := ((spin x i).join a).join ((spin _ j).join (ih d.2))
    simpa [Nat.add_comm] using b

theorem five : Walk bbwt source goal 5 := replay moves (by native_decide)

#print axioms obstruction
#print axioms five
end LinearBBWT.Five
