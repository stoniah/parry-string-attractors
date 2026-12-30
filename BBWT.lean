import BBWT.Definition

/-! Entry point. The declarations below use the concrete transform.
    There are no external mathematical assumptions. -/
namespace LinearBBWT
set_option autoImplicit false

theorem sortingBound (w F : Word) (a : Nat) (an : w.Perm F)
    (sorted : Ordered F) (mem : a ∈ w) (small : ∀ c ∈ w, a ≤ c) :
    ∃ n, n ≤ 2 * (w.length - w.count a) ∧ Path bbwt inverse w F n := by
  rw [an.length_eq,an.count_eq]
  exact sorting bbwtFacts w F a an sorted (an.mem_iff.mp mem)
    (fun c hc => small c (an.mem_iff.mpr hc))

end LinearBBWT
