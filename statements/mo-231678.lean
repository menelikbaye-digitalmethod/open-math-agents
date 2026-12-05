import Mathlib

open Matrix

namespace OMA.S_mo_231678

/-- Hermitian blocks alone cannot ensure any positive stable step size.
For every nonempty choice of block sizes and every right-stochastic A,
there are Hermitian blocks for which the spectral radius is at least one
at every positive step size. -/
theorem main : ∀ (M N : Type) [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    [Nonempty M] [Nonempty N] (A : Matrix (M × N) (M × N) ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) →
      ∃ R : N → Matrix M M ℂ, (∀ k, (R k).IsHermitian) ∧
        ∀ μ : ℝ, 0 < μ →
          1 ≤ spectralRadius ℂ
            (A.map Complex.ofReal * blockDiagonal (fun k => 1 - (μ : ℂ) • R k)) := by
  sorry

end OMA.S_mo_231678
