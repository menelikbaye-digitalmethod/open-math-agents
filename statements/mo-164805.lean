import Mathlib

/-!
# Expected normalized Gaussian exponentials

Source: https://mathoverflow.net/questions/164805
Credit: @strickvl

Restricting to the selected coordinates gives their marginal covariance.
A common mean cancels from the ratio, so the full covariance formula and
sharp fixed-variance upper bound below use centered Gaussians.
-/

namespace OMA.S_mo_164805

open MeasureTheory ProbabilityTheory

noncomputable def share {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.exp (x i) / ∑ j, Real.exp (x j)

noncomputable def meanShare {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) : ℝ :=
  ∫ x, share i x ∂(multivariateGaussian 0 S)

noncomputable def upper (k : ℕ) (σ : ℝ) : ℝ :=
  ∫ z : ℝ, (1+(k-1 : ℕ)*Real.exp (2*σ*z))⁻¹ ∂(gaussianReal 0 1)

noncomputable def approximation {k : ℕ} (i : Fin k) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  let M := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j => x j)
  let s := ∑ j, Real.exp (x j - M)
  Real.exp (x i-M) / k * ∑ h ∈ Finset.range N, (1-s/k)^h

theorem main : (∀ k : ℕ, 2 ≤ k → ∀ (i : Fin k) (σ : ℝ), 0 ≤ σ →
    IsGreatest {v : ℝ | ∃ S : Matrix (Fin k) (Fin k) ℝ,
      S.PosSemidef ∧ (∀ j, S j j = σ^2) ∧ v = meanShare S i} (upper k σ)) ∧
    (∀ k : ℕ, 0 < k → ∀ (i : Fin k) (S : Matrix (Fin k) (Fin k) ℝ), S.PosSemidef →
      ∀ N : ℕ, |meanShare S i -
        ∫ x, approximation i N x ∂(multivariateGaussian 0 S)| ≤ (1-1/(k : ℝ))^N) ∧
    (∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (σ : ℝ), S.PosSemidef →
      (∀ j, S j j = σ^2) → (meanShare S 0 ≤ meanShare S 1 ↔ S 1 2 ≤ S 0 2)) := by
  sorry

end OMA.S_mo_164805
