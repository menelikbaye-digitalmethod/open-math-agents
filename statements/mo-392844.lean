import Mathlib

/-! # Profinite projective and free modules
Source: https://mathoverflow.net/questions/392844

In positive PD dimension, the regular completed group-ring module is
itself profinite projective, and its top cohomology is nonzero. We state
the obstruction uniformly for profinite rings R (in particular the
completed group ring), abstracting the cohomology H with coefficients in R
by the given top-degree PD isomorphism. -/

namespace OMA.S_mo_392844

def ProfiniteProjective (R M : Type*) [Ring R] [TopologicalSpace R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] : Prop :=
  ∀ (X Y : Type) [AddCommGroup X] [Module R X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [ContinuousAdd X] [ContinuousSMul R X]
    [AddCommGroup Y] [Module R Y] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    [ContinuousAdd Y] [ContinuousSMul R Y]
    (q : X →L[R] Y), Function.Surjective q →
    ∀ f : M →L[R] Y, ∃ g : M →L[R] X, ∀ m, q (g m) = f m

theorem main :
    ∀ (R : Type) [Ring R] [TopologicalSpace R]
      [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
      [IsTopologicalRing R] (p : ℕ) [Fact p.Prime]
      (d : ℕ) (_hd : 0 < d) (H : ℕ → Type) [∀ s, AddCommGroup (H s)]
      (_topPD : H d ≃+ ℤ_[p]),
      ProfiniteProjective R R ∧ ¬ ∀ s : ℕ, s ≠ 0 → Subsingleton (H s) := by
  sorry

end OMA.S_mo_392844
