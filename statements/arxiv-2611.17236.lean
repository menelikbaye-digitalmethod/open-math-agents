import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Sharp second-order maximum of a random permutation characteristic polynomial

Source: https://arxiv.org/abs/2611.17236v1 (Nicholas A. Cook and Haotian Gu, Conjecture 1.6)
Credit: @OriRune
-/

namespace OMA.S_arxiv_2611_17236

open Filter MeasureTheory ProbabilityTheory

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def permutationMatrix {n : ℕ} (π : Perm n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = π j then 1 else 0

noncomputable def maxLog {n : ℕ} (π : Perm n) : ℝ :=
  Real.log (sSup {r : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧
    r = ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - permutationMatrix π).det‖})

/-- The cycle type records lengths at least two, so add the fixed points. -/
noncomputable def cycleCount {n : ℕ} (π : Perm n) : ℕ :=
  π.cycleType.card + (n - π.support.card)

/-- The explicit log-Laplace transform for `u ↦ log |1 − exp(2πiu)|`. -/
noncomputable def logLaplace (θ : ℝ) : ℝ :=
  θ * Real.log 2 - (Real.log Real.pi) / 2 +
    Real.log (Real.Gamma ((1 + θ) / 2)) - Real.log (Real.Gamma (1 + θ / 2))

/-- With independent sample spaces, the conditional probability at a fixed path of
`W` is the measure over samples of `B`. -/
def HasSurvivalExponent {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') (B : NNReal → Ω → ℝ) (W : NNReal → Ω' → ℝ)
    (β g : ℝ) : Prop :=
  ∀ᵐ w ∂ν, Tendsto
    (fun t : NNReal =>
      Real.log (μ.real {b | ∀ s : NNReal, s ≤ t → β * W s w ≤ B s b + 1}) /
        Real.log (t : ℝ))
    atTop (nhds (-g))

noncomputable def scaledRemainder {n : ℕ} (θ : ℝ) (π : Perm n) : ℝ :=
  (logLaplace θ / θ * (cycleCount π : ℝ) + Real.log (n : ℝ) / θ - maxLog π) /
    Real.log (Real.log (n : ℝ))

noncomputable def errorProbability (n : ℕ) (θ c ε : ℝ) : ℝ :=
  ((Finset.univ.filter (fun π : Perm n => ε ≤ |scaledRemainder θ π - c|)).card : ℝ) /
    (Fintype.card (Perm n) : ℝ)

theorem main :
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (B : NNReal → Ω → ℝ) (W : NNReal → Ω' → ℝ),
      IsBrownianReal B μ → IsBrownianReal W ν →
      ∀ θ : ℝ, 0 < θ → 0 < deriv logLaplace θ →
        θ * deriv logLaplace θ - logLaplace θ = 1 →
        0 < deriv (deriv logLaplace) θ →
        ∀ g : ℝ, HasSurvivalExponent μ ν B W
          (1 / (θ * Real.sqrt (deriv (deriv logLaplace) θ))) g →
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n : ℕ => errorProbability n θ ((1 / 2 + 2 * g) / θ) ε)
              atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2611_17236
