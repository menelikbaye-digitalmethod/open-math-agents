import Mathlib

/-!
Source: https://mathoverflow.net/questions/120346
Credit: @joaonevess

The question asks: Now, when are the moments finite as $n\to \infty$?
It defines the moments as $\mathbb{E}(AX)^n$, with A Hermitian,
$X=ZZ^*$, $Z=\mu+Y$, and K > N, and explicitly offers the simplification:
If it simplifies, let Y be complex Gaussian.

The sole answer settles this Gaussian version by showing that each finite
power has a finite expectation. We retain the arbitrary deterministic mean
matrix μ, the centered independent complex Gaussian entries of Y, and the
Hermitian and dimension assumptions. The argument covers arbitrary entry
variances, including the equal-variance case the question also allows.
A complex Gaussian variable is Gaussian as a random vector over ℝ.
The adjoint is conjugate transpose. Finiteness at every order means
Bochner integrability of the matrix power for every natural exponent,
equivalently absolute integrability of all its finitely many entries.
-/

namespace OMA.S_mo_120346

open MeasureTheory ProbabilityTheory Matrix

universe u

theorem main : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    ∀ (N K : ℕ), N < K →
      ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian →
        ∀ (μ : Matrix (Fin N) (Fin K) ℂ) (Y : Ω → Matrix (Fin N) (Fin K) ℂ),
          (∀ i j, HasGaussianLaw (fun ω => Y ω i j) P) →
          (∀ i j, (∫ ω, Y ω i j ∂P) = 0) →
          iIndepFun (fun ij : Fin N × Fin K => fun ω => Y ω ij.1 ij.2) P →
          ∀ (n : ℕ) (i j : Fin N),
            Integrable (fun ω => ((A * ((μ + Y ω) * (μ + Y ω)ᴴ)) ^ n) i j) P := by
  sorry

end OMA.S_mo_120346
