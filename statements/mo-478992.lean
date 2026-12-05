import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping

/-!
# An integrable time-dependent diffusion Lipschitz constant

Source: Mr_3_7, https://mathoverflow.net/questions/478992 (CC BY-SA 4.0).
This is the final edited question about a locally integrable bound on the
ordinary state-space Lipschitz constant. As in the question, the growth bound
on each state ball uses the diffusion norm, and coefficients are deterministic.
The initial-state growth hypothesis is included in squared form for the diffusion
at the origin. Weak existence is expressed by the stopped coordinate martingale
problem, so a failure of weak existence also rules out strong existence.
-/

namespace OMA.S_mo_478992

open Set MeasureTheory ProbabilityTheory Finset
open scoped NNReal

abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Diffusion (d : ℕ) := Fin d → Fin d → ℝ

/-- Real functions integrable from time zero over every finite horizon. -/
def IntegrableInTime (g : ℝ → ℝ) : Prop :=
  ∀ T > 0, IntegrableOn g (Ioo 0 T)

noncomputable def diffusionSq {d : ℕ} (a : Diffusion d) : ℝ :=
  ∑ i, ∑ j, (a i j) ^ 2

noncomputable def diffusionNorm {d : ℕ} (a : Diffusion d) : ℝ :=
  Real.sqrt (diffusionSq a)

/-- Entry `(i,j)` of the covariance matrix `a aᵀ`. -/
noncomputable def covariance {d : ℕ} (a : Diffusion d) (i j : Fin d) : ℝ :=
  ∑ k, a i k * a j k

noncomputable def stoppedMartingale {Ω : Type} {d : ℕ} (b : ℝ → State d → State d)
    (X : ℝ≥0 → Ω → State d) (τ : Ω → ℝ≥0) (i : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X (min t (τ ω)) ω i - X 0 ω i -
    ∫ s in Ioo 0 (↑(min t (τ ω)) : ℝ), b s (X s.toNNReal ω) i

noncomputable def stoppedCovariance {Ω : Type} {d : ℕ}
    (σ : ℝ → State d → Diffusion d)
    (X : ℝ≥0 → Ω → State d) (τ : Ω → ℝ≥0)
    (i j : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioo 0 (↑(min t (τ ω)) : ℝ), covariance (σ s (X s.toNNReal ω)) i j

/-- Weak local solution in the continuous-path martingale formulation.
The increasing finite stopping times localize the coordinate martingales and
have an almost surely positive supremum. -/
def HasWeakLocalSolution {d : ℕ} (b : ℝ → State d → State d)
    (σ : ℝ → State d → Diffusion d) (x₀ : State d) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
    letI := mΩ
    ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → State d) (τ : ℕ → Ω → ℝ≥0),
        StronglyAdapted F X ∧
        (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
        (∀ᵐ ω ∂P, X 0 ω = x₀ ∧ Monotone (fun n => τ n ω) ∧
          (∃ n, 0 < τ n ω) ∧ ∀ n, Continuous (fun t : ℝ≥0 => X (min t (τ n ω)) ω)) ∧
        (∀ n (t : ℝ≥0), ∀ᵐ ω ∂P,
          IntegrableOn (fun s => ‖b s (X s.toNNReal ω)‖)
            (Ioo 0 (↑(min t (τ n ω)) : ℝ)) ∧
          IntegrableOn (fun s => diffusionSq (σ s (X s.toNNReal ω)))
            (Ioo 0 (↑(min t (τ n ω)) : ℝ))) ∧
        (∀ n i, Martingale (stoppedMartingale b X (τ n) i) F P) ∧
        ∀ n i j, Martingale (fun t ω =>
          stoppedMartingale b X (τ n) i t ω * stoppedMartingale b X (τ n) j t ω -
            stoppedCovariance σ X (τ n) i j t ω) F P

theorem main : ∀ d : ℕ, 0 < d →
    ∀ (b : ℝ → State d → State d) (σ : ℝ → State d → Diffusion d),
      Measurable (Function.uncurry b) → Measurable (Function.uncurry σ) →
      (∀ t, Continuous (b t)) → (∀ t, Continuous (σ t)) →
      IntegrableInTime (fun t => ‖b t 0‖ + diffusionSq (σ t 0)) →
      (∀ R > 0, ∃ bound : ℝ → ℝ, IntegrableInTime bound ∧
        ∀ t ≥ 0, ∀ x, ‖x‖ ≤ R → ‖b t x‖ + diffusionNorm (σ t x) ≤ bound t) →
      (∃ L : ℝ → ℝ, IntegrableInTime L ∧
        ∀ t ≥ 0, ∀ x y, ‖b t x - b t y‖ + diffusionNorm (σ t x - σ t y) ≤
          L t * ‖x - y‖) →
      ∀ x₀ : State d, HasWeakLocalSolution b σ x₀ := by
  sorry

end OMA.S_mo_478992
