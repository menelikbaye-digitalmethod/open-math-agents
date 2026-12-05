import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

namespace OMA.S_mo_107039

abbrev OffDiagonal (Ω : Type*) := {xy : Ω × Ω // xy.1 ≠ xy.2}

abbrev FunctionAndSlopes (Ω : Type*) [MetricSpace Ω] :=
  WithLp 1 ((BoundedContinuousFunction Ω ℝ) × lp (fun _ : OffDiagonal Ω => ℝ) ∞)

/-- A bounded continuous function paired with its bounded difference quotients. -/
def lipschitzSubmodule (Ω : Type*) [MetricSpace Ω] :
    Submodule ℝ (FunctionAndSlopes Ω) where
  carrier := {f | ∀ xy : OffDiagonal Ω,
    f.fst xy.val.1 - f.fst xy.val.2 = dist xy.val.1 xy.val.2 * f.snd xy}
  zero_mem' := by
    intro xy
    change (0 : ℝ) - 0 = dist xy.val.1 xy.val.2 * 0
    simp
  add_mem' {f g} hf hg := by
    intro xy
    have hfx := hf xy
    have hgx := hg xy
    change (f.fst xy.val.1 + g.fst xy.val.1) - (f.fst xy.val.2 + g.fst xy.val.2) =
      dist xy.val.1 xy.val.2 * (f.snd xy + g.snd xy)
    rw [mul_add, ← hfx, ← hgx]
    ring
  smul_mem' c {f} hf := by
    intro xy
    change c * f.fst xy.val.1 - c * f.fst xy.val.2 =
      dist xy.val.1 xy.val.2 * (c * f.snd xy)
    rw [← mul_sub, hf xy]
    ring

def BoundedLipschitz (Ω : Type*) [MetricSpace Ω] := ↥(lipschitzSubmodule Ω)

noncomputable instance {Ω : Type*} [MetricSpace Ω] : NormedAddCommGroup (BoundedLipschitz Ω) :=
  inferInstanceAs (NormedAddCommGroup ↥(lipschitzSubmodule Ω))

noncomputable instance {Ω : Type*} [MetricSpace Ω] : NormedSpace ℝ (BoundedLipschitz Ω) :=
  inferInstanceAs (NormedSpace ℝ ↥(lipschitzSubmodule Ω))

instance {Ω : Type*} [MetricSpace Ω] : CompleteSpace (BoundedLipschitz Ω) := by
  change CompleteSpace ↥(lipschitzSubmodule Ω)
  apply IsComplete.completeSpace_coe
  apply IsClosed.isComplete
  change IsClosed {f : FunctionAndSlopes Ω | ∀ xy : OffDiagonal Ω,
    f.fst xy.val.1 - f.fst xy.val.2 = dist xy.val.1 xy.val.2 * f.snd xy}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro xy
  let fstMap := WithLp.fstL 1 ℝ (BoundedContinuousFunction Ω ℝ) (lp (fun _ : OffDiagonal Ω => ℝ) ∞)
  let sndMap := WithLp.sndL 1 ℝ (BoundedContinuousFunction Ω ℝ) (lp (fun _ : OffDiagonal Ω => ℝ) ∞)
  exact isClosed_eq
    (((BoundedContinuousFunction.evalCLM ℝ xy.val.1).continuous.comp fstMap.continuous).sub
      ((BoundedContinuousFunction.evalCLM ℝ xy.val.2).continuous.comp fstMap.continuous))
    (continuous_const.mul ((lp.evalCLM ℝ (fun _ : OffDiagonal Ω => ℝ) ∞ xy).continuous.comp
      sndMap.continuous))

def testFunction {Ω : Type*} [MetricSpace Ω] (f : BoundedLipschitz Ω) :
    BoundedContinuousFunction Ω ℝ :=
  (show ↥(lipschitzSubmodule Ω) from f).val.fst

noncomputable def constOne (Ω : Type*) [MetricSpace Ω] : BoundedLipschitz Ω :=
  show ↥(lipschitzSubmodule Ω) from
  ⟨WithLp.toLp 1 (BoundedContinuousFunction.const Ω 1, 0), by
    intro xy
    change (1 : ℝ) - 1 = dist xy.val.1 xy.val.2 * 0
    simp⟩

noncomputable def expectation {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : ProbabilityMeasure Ω) : BoundedLipschitz Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, testFunction f x ∂(μ : Measure Ω)
      map_add' := fun f g => by
        change (∫ x, testFunction f x + testFunction g x ∂(μ : Measure Ω)) = _
        exact integral_add ((testFunction f).integrable _) ((testFunction g).integrable _)
      map_smul' := fun c f => by
        change (∫ x, c • testFunction f x ∂(μ : Measure Ω)) = _
        exact integral_smul c _ }
    1 (fun f => by
      let pair := (show ↥(lipschitzSubmodule Ω) from f).val
      change ‖∫ x, testFunction f x ∂(μ : Measure Ω)‖ ≤ 1 * ‖pair‖
      rw [one_mul, WithLp.prod_norm_eq_of_L1]
      exact
        (testFunction f).norm_integral_le_norm (μ : Measure Ω) |>.trans
          (le_add_of_nonneg_right (norm_nonneg pair.snd)))

/-- Pointwise action of a Markov transition kernel on test functions. -/
def ActsByKernel {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    (L : (BoundedLipschitz Ω →L[ℝ] BoundedLipschitz Ω)) (κ : Kernel Ω Ω) : Prop :=
  ∀ f x, testFunction (L f) x = ∫ y, testFunction f y ∂κ x

/-- The common exponential rate leaves a spectral gap below the constant functions. -/
def HasGap {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (L : (BoundedLipschitz Ω →L[ℝ] BoundedLipschitz Ω)) (μ : ProbabilityMeasure Ω) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ‖L ^ n - (expectation μ).smulRight (constOne Ω)‖ ≤ C * r ^ n

/--
https://mathoverflow.net/questions/107039

Are expectations under the unique invariant probabilities real analytic in
the perturbation parameter near zero? A bounded Lipschitz test function is
represented by its function values and difference quotients, with the sum of
their supremum norms. Markov transition kernels act by pointwise integration.
Invariance is equality after composing the measure with the transition kernel.
A uniform spectral gap means that powers converge to the invariant projection
with an exponential rate bounded away from one throughout a neighborhood.
The compactness and perturbation hypotheses are imposed on these operators.
The family outside the neighborhood does not affect analyticity at zero.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main :
    ∀ (Ω : Type) [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
      (L Δ : (BoundedLipschitz Ω →L[ℝ] BoundedLipschitz Ω)) (κ : ℝ → Kernel Ω Ω) (μ : ℝ → ProbabilityMeasure Ω),
      Δ (constOne Ω) = 0 → ‖Δ‖ ≤ 1 →
      (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ ε in 𝓝 (0 : ℝ),
        IsMarkovKernel (κ ε) ∧ ActsByKernel (L + ε • Δ) (κ ε) ∧
        κ ε ∘ₘ (μ ε : Measure Ω) = (μ ε : Measure Ω) ∧
        (∀ ν : ProbabilityMeasure Ω, κ ε ∘ₘ (ν : Measure Ω) = (ν : Measure Ω) → ν = μ ε) ∧
        IsCompactOperator (L + ε • Δ : (BoundedLipschitz Ω →L[ℝ] BoundedLipschitz Ω)) ∧
        HasGap (L + ε • Δ) (μ ε) r) →
      ∀ g : BoundedLipschitz Ω, AnalyticAt ℝ (fun ε : ℝ => expectation (μ ε) g) 0 := by
  sorry

end OMA.S_mo_107039
