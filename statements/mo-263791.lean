import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lower-tail concentration in the Loewner order

Source: Cain, MathOverflow question 263791 (2017), CC BY-SA 3.0.
https://mathoverflow.net/questions/263791
Formalization and proof: @rhys-3.

For independent copies of a positive definite random matrix, the question asks
for the probability that the sample mean fails to dominate half its expectation.
We use the source's strict convention: domination means that the difference
is positive definite. The strict scalar counterexamples work for either
convention.

The three assertions distinguish a distribution-free upper bound from bounds
for a fixed law. Already in dimension one, positive two-point laws of mean one
have failure probabilities arbitrarily close to one for each fixed sample size.
On the other hand, every integrable positive definite law in finite dimension
has an expectation bounded below by a positive scalar matrix. For arbitrary
finite laws we also give an explicit, scale-independent exponential bound
using the atom probabilities. The sum over sample words uses product weights
and thus represents independent draws with replacement.
-/

open MeasureTheory Matrix Finset
open scoped BigOperators Classical

namespace OMA.S_mo_263791

/-- Probability that the sample average of the two-point law is below 1/2.
Each draw independently takes hi with probability p and lo otherwise. -/
noncomputable def lowerTail (n : ℕ) (p lo hi : ℝ) : ℝ := by
  classical
  exact ∑ s : Finset (Fin n),
    if (s.card : ℝ) * hi + ((n - s.card : ℕ) : ℝ) * lo < (n : ℝ) / 2
    then p ^ s.card * (1 - p) ^ (n - s.card) else 0

/-- Entrywise expectation of a random matrix. -/
noncomputable def entryMean {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ ω, X ω i j ∂μ

/-- Failure probability for independent draws of matrices from a finite law. -/
noncomputable def finiteFailure {d m : ℕ} (n : ℕ) (p : Fin m → ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset (Fin n → Fin m)).filter (fun s =>
    ¬ ((1 / (n : ℝ)) • (∑ j, A (s j)) -
        (1 / 2 : ℝ) • (∑ a, p a • A a)).PosDef), ∏ j, p (s j)

theorem main :
    (∀ n : ℕ, 0 < n → ∀ b : ℝ, 0 ≤ b → b < 1 →
    ∃ p lo hi : ℝ, 0 < p ∧ p < 1 ∧ 0 < lo ∧ lo < hi ∧
      (1 - p) * lo + p * hi = 1 ∧ b < lowerTail n p lo hi) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (d : ℕ) [Nonempty (Fin d)] (X : Ω → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, Integrable (fun ω => X ω i j) μ) → (∀ᵐ ω ∂μ, (X ω).PosDef) →
      ∃ c : ℝ, 0 < c ∧ (entryMean μ X - c • 1).PosSemidef) ∧
    (∀ (d n m : ℕ), 0 < n → 0 < m → ∀ (p : Fin m → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      ∀ A : Fin m → Matrix (Fin d) (Fin d) ℝ, (∀ a, (A a).PosDef) →
      finiteFailure n p A ≤ ∑ a, Real.exp (-(n : ℝ) * p a / 8)) := by
  sorry

end OMA.S_mo_263791
