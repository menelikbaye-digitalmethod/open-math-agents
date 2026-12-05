import Mathlib

/-!
# MathOverflow 334030: Arithmetic structure of non-zero cumulants

Source: https://mathoverflow.net/questions/334030
Credit: @YevhenDiachenko0

For a non-Gaussian random variable `X` let `A_X` be the set of indices `i` whose `i`-th cumulant is
non-zero (infinite by Marcinkiewicz's theorem). The question asks whether there is a lower bound
`c > 0`, independent of `X`, on the density of `A_X` in `ℕ` (its last sentence, how sparse `A_X`
can be, is open-ended). `main` asserts such a uniform bound. Conventions: `X` is given by its law
`μ`, a probability measure on `ℝ` with all moments finite; the cumulants are defined from the
moments by the standard recursion `m_{n+1} = ∑_{k=0}^{n} C(n,k) κ_{k+1} m_{n-k}` (they are the
Taylor coefficients of the logarithm of the characteristic function whenever those exist);
non-Gaussian means `μ` is not `gaussianReal m v` for any mean `m` and variance `v ≥ 0` (so point
masses, which have no non-zero cumulant beyond the first, are excluded as degenerate Gaussians);
density is taken in the weakest sense, the upper density: `#(A_X ∩ [1, N]) ≥ c N` for infinitely
many `N`. A refutation therefore also rules out a uniform bound on the lower or natural density.
-/

namespace OMA.S_mo_334030

open MeasureTheory

/-- The `n`-th moment of a distribution `μ` on `ℝ`. -/
noncomputable def mom (μ : Measure ℝ) (n : ℕ) : ℝ := ∫ x, x ^ n ∂μ

/-- The cumulants of `μ`, defined from the moments by the standard recursion
`m_{n+1} = ∑_{k=0}^{n} C(n,k) κ_{k+1} m_{n-k}` (index `0` is given the value `0`). -/
noncomputable def cum (μ : Measure ℝ) : ℕ → ℝ
  | 0 => 0
  | (n + 1) => mom μ (n + 1) -
      ∑ k : Fin n, (n.choose k : ℝ) * cum μ (k + 1) * mom μ (n - k)

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) →
    (∀ (m : ℝ) (v : NNReal), μ ≠ ProbabilityTheory.gaussianReal m v) →
    ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      c * N ≤ (({i : ℕ | i ∈ Finset.Icc 1 N ∧ cum μ i ≠ 0}).ncard : ℝ) := by
  sorry

end OMA.S_mo_334030
