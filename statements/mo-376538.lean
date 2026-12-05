import Mathlib

/-!
Source: https://mathoverflow.net/questions/376538
Credit: @joaonevess

The question starts with a Gaussian vector (X₁, …, Xₙ) and Z = ∑ᵢ |Xᵢ|.
Its question is:
  But is there a way to find the largest t₀ >0 such that E(e^(t₀Z²)) < ∞?

The posted answer using the sign vectors δ ∈ {-1,1}ⁿ gives the full threshold:
t must lie below 1/(2 σ²(δ)) for every sign vector with positive signed-sum
variance σ²(δ). Thus the supremum is the reciprocal of twice the largest
signed-sum variance, with no largest admissible t. If all the variances
are zero, every positive t is admissible. The exact open range is stated
as the finite collection of inequalities 2 t σ²(δ) < 1, which also covers
the zero-variance convention. The proof uses the maximum of the squared
signed sums, taking both signs of every linear form.

HasGaussianLaw is the joint Gaussian law of X on real Euclidean n-space,
expressing that all linear forms are Gaussian. The Boolean sign vectors
encode -1 and 1. Var is the variance under P of the corresponding real
signed sum. The positive exponential has finite expectation exactly when
it is integrable. No centering of the Gaussian vector is assumed.
-/

namespace OMA.S_mo_376538

open MeasureTheory ProbabilityTheory

def signWeight (b : Bool) : ℝ := if b then 1 else -1

def signedSum {n : ℕ} (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, signWeight (s i) * x i

def absSum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, |x i|

theorem main :
    ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (X : Ω → EuclideanSpace ℝ (Fin n)), HasGaussianLaw X P →
    ∀ t : ℝ, 0 < t →
    (Integrable (fun ω => Real.exp (t * absSum (X ω) ^ 2)) P ↔
      ∀ s : Fin n → Bool, 2 * t * Var[fun ω => signedSum s (X ω); P] < 1) := by
  sorry

end OMA.S_mo_376538
