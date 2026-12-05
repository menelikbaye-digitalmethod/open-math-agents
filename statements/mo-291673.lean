import Mathlib

namespace OMA.S_mo_291673

/-!
MathOverflow 291673, "Quantifying the effect of noise on the posterior variance in Gaussian
processes" (https://mathoverflow.net/questions/291673).

For a mean-zero Gaussian process with covariance kernel `k(x,x') ∈ [0,1]` on a compact domain,
sampled points `x₁,…,xₙ`, query point `x` and noise variance `σ² ≤ 1`, the posterior variances are
`σₙ²(x) = k(x,x) − k(x)ᵀ(K + σ²I)⁻¹k(x)` (noisy) and `σ̃ₙ²(x) = k(x,x) − k(x)ᵀK⁻¹k(x)` (noiseless).
"is it true that σₙ²(x) ≤ σ̃ₙ²(x) + Cσ² for some universal constant C? ... if it makes things
easier, I would be happy for C to depend on the covariance function k, and/or on the input
domain X (e.g., even the simple choices X = [0,1] ...)".

`main` is the weakest form the asker accepts, on the domain `X = [0,1]`: for every symmetric,
positive semidefinite kernel `k` on `[0,1]` with values in `[0,1]` there is a constant `C`
(depending on `k`) such that for all `n`, sample points, query point and `0 < σ² ≤ 1` with `K`
invertible, `σₙ²(x) ≤ σ̃ₙ²(x) + C σ²`.
-/

theorem main :
    ∀ k : ℝ → ℝ → ℝ,
      (∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        k s t = k t s ∧ k s t ∈ Set.Icc (0 : ℝ) 1) →
      (∀ (n : ℕ) (xs : Fin n → ℝ) (c : Fin n → ℝ), (∀ i, xs i ∈ Set.Icc (0 : ℝ) 1) →
        0 ≤ ∑ i, ∑ j, c i * c j * k (xs i) (xs j)) →
      ∃ C : ℝ, ∀ (n : ℕ) (xs : Fin n → ℝ) (x σ2 : ℝ),
        (∀ i, xs i ∈ Set.Icc (0 : ℝ) 1) → x ∈ Set.Icc (0 : ℝ) 1 → 0 < σ2 → σ2 ≤ 1 →
        let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => k (xs i) (xs j)
        let kx : Fin n → ℝ := fun i => k x (xs i)
        K.det ≠ 0 →
        k x x - dotProduct kx (Matrix.mulVec (K + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ kx) ≤
          (k x x - dotProduct kx (Matrix.mulVec K⁻¹ kx)) + C * σ2 := by
  sorry

end OMA.S_mo_291673
