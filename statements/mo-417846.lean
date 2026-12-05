import Mathlib

/-!
# Uniform occupation estimates for uniformly elliptic diffusions

Source: https://mathoverflow.net/questions/417846
Credit: @romechenko

The SDE is expressed through its martingale problem. On each fixed
time horizon, the small-set occupation bound is uniform over the
coefficients under the stated growth and ellipticity bounds. A
separate one-dimensional Brownian statement explains the dependence
on the time horizon.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal NNReal

namespace OMA.S_mo_417846

abbrev Point (d : ℕ) := Fin d → ℝ

noncomputable def euclideanNorm {d : ℕ} (x : Point d) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2)

noncomputable def coordinateDerivative {d : ℕ} (f : Point d → ℝ) (i : Fin d) (x : Point d) : ℝ :=
  deriv (fun h : ℝ => f (x + h • Pi.single i 1)) 0

noncomputable def generator {d : ℕ}
    (b : Point d → Point d) (σ : Point d → Fin d → Fin d → ℝ)
    (f : Point d → ℝ) (x : Point d) : ℝ :=
  (∑ i, b x i * coordinateDerivative f i x) +
    (∑ i, ∑ j, (∑ k, σ x i k * σ x j k) * coordinateDerivative (coordinateDerivative f i) j x) / 2

abbrev history {Ω E : Type*} [MeasurableSpace E]
    (X : ℝ≥0 → Ω → E) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s : Set.Iic t, MeasurableSpace.comap (X s.val) inferInstance

noncomputable def testProcess {Ω : Type*} {d : ℕ}
    (b : Point d → Point d) (σ : Point d → Fin d → Fin d → ℝ)
    (X : ℝ≥0 → Ω → Point d) (f : Point d → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (X t ω) - f (X 0 ω) -
    ∫ s in Set.Icc (0 : ℝ) (t : ℝ), generator b σ f (X s.toNNReal ω)

def SolvesMartingaleProblem {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (b : Point d → Point d) (σ : Point d → Fin d → Fin d → ℝ)
    (X : ℝ≥0 → Ω → Point d) : Prop :=
  (∀ t, Measurable (X t)) ∧
  (∀ ω, Continuous (fun t => X t ω)) ∧
  (∀ᵐ ω ∂P, X 0 ω = 0) ∧
  ∀ f : Point d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    (∀ t, Integrable (testProcess b σ X f t) P) ∧
    ∀ (s t : ℝ≥0), s ≤ t → ∀ A : Set Ω, @MeasurableSet Ω (history X s) A →
      (∫ ω in A, testProcess b σ X f t ω ∂P) =
        ∫ ω in A, testProcess b σ X f s ω ∂P

noncomputable def occupiedTime {Ω E : Type*}
    (X : ℝ≥0 → Ω → E) (U : Set E) (T : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact ∫ s in Set.Icc (0 : ℝ) (T : ℝ), if X s.toNNReal ω ∈ U then 1 else 0

theorem main :
    (∀ (d : ℕ) (T : ℝ≥0) (L C D M ε h : ℝ),
      0 < d → 0 < T → 0 < L → 0 < C → 0 < D → 0 < M → 0 < ε → 0 < h →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (b : Point d → Point d) (σ : Point d → Fin d → Fin d → ℝ)
          (X : ℝ≥0 → Ω → Point d),
          (∀ x y, euclideanNorm (b x - b y) ≤ L * euclideanNorm (x - y)) →
          euclideanNorm (b 0) < M →
          (∀ x i j, |σ x i j| < D) →
          (∀ i j, Measurable (fun x => σ x i j)) →
          (∀ (x ξ : Point d), C * (∑ i, (ξ i) ^ 2) ≤
            ∑ k, (∑ i, ξ i * σ x i k) ^ 2) →
          SolvesMartingaleProblem P b σ X →
          ∀ U : Set (Point d), MeasurableSet U → volume U < ENNReal.ofReal δ →
            (P {ω | h < occupiedTime X U T ω}).toReal < ε) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      (∀ t, Measurable (B t)) → (∀ ω, Continuous (fun t => B t ω)) →
      ∀ a h : ℝ, 0 < a → 0 < h →
        Tendsto (fun T : ℝ≥0 =>
          (P {ω | h < occupiedTime B (Set.Ioo 1 (1 + a)) T ω}).toReal)
          atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_417846
