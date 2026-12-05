import Mathlib

/-!
# Compatibility of Higher-Order Slow-Manifold Reduction and Continuum Limits in Adaptive Networks

Source: https://arxiv.org/abs/2606.12607v1
Credit: @marcusbuffett

Conjecture 6.1, for the Lyapunov–Perron selection used in Sections 4–5.
The reduced graphs are evaluated on compatible real phase lifts.
-/

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section

namespace OMA.S_arxiv_2606_12607

abbrev Linfty {α : Type*} [MeasurableSpace α] (μ : Measure α) :=
  MeasureTheory.Lp ℝ ∞ μ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- The interaction kernel in the fast equation. -/
def fastField (H : ℝ × ℝ → ℝ) (hH : Continuous H) (M : ℝ)
    (hM : ∀ z, ‖H z‖ ≤ M) (θ : Linfty μ) : Linfty (μ.prod μ) :=
  (MemLp.of_bound (μ := μ.prod μ)
    (hH.measurable.comp (((Lp.stronglyMeasurable θ).measurable.comp measurable_fst).prodMk
      ((Lp.stronglyMeasurable θ).measurable.comp measurable_snd))).aestronglyMeasurable
    M (Eventually.of_forall fun z => hM (θ z.1, θ z.2))).toLp _

/-- Integration in the second label. -/
def row (f : Linfty (μ.prod μ)) (x : α) : ℝ := ∫ y, f (x, y) ∂μ

def rowIntegral (f : Linfty (μ.prod μ)) : Linfty μ := by
  have hbound : ∀ᵐ z ∂(μ.prod μ), ‖f z‖ ≤ ‖f‖ := by
    filter_upwards [ae_le_eLpNormEssSup (μ := μ.prod μ) (f := f)] with z hz
    rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at hz
    simpa using ENNReal.toReal_mono (by simp) hz
  have hs : MeasurableSet {z : α × α | ‖f z‖ ≤ ‖f‖} :=
    measurableSet_le (Lp.stronglyMeasurable f).norm.measurable measurable_const
  have hr : ∀ᵐ x ∂μ, ‖row f x‖ ≤ ‖f‖ := by
    filter_upwards [(Measure.ae_prod_iff_ae_ae hs).mp hbound] with x hx
    simpa [row, measureReal_def] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f (x, y)) hx
  exact (MemLp.of_bound (Lp.stronglyMeasurable f).integral_prod_right'.aestronglyMeasurable
    ‖f‖ hr).toLp (row f)

structure Coupling where
  phase : ℝ → ℝ
  target : ℝ × ℝ → ℝ
  phaseBound : ℝ≥0
  targetBound : ℝ≥0
  phaseLip : ℝ≥0
  targetLip : ℝ≥0
  phase_bounded : ∀ x, ‖phase x‖ ≤ phaseBound
  target_bounded : ∀ x, ‖target x‖ ≤ targetBound
  phase_lipschitz : LipschitzWith phaseLip phase
  target_lipschitz : LipschitzWith targetLip target

def targetWeights (P : Coupling) (θ : Linfty μ) : Linfty (μ.prod μ) :=
  fastField P.target P.target_lipschitz.continuous P.targetBound P.target_bounded θ

def interaction (P : Coupling) (θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    Linfty (μ.prod μ) := by
  have hbound : ∀ᵐ z ∂(μ.prod μ), ‖a z‖ ≤ ‖a‖ := by
    filter_upwards [ae_le_eLpNormEssSup (μ := μ.prod μ) (f := a)] with z hz
    rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at hz
    simpa using ENNReal.toReal_mono (by simp) hz
  exact (MemLp.of_bound (μ := μ.prod μ)
    ((Lp.stronglyMeasurable a).measurable.mul
      (P.phase_lipschitz.continuous.measurable.comp
        (((Lp.stronglyMeasurable θ).measurable.comp measurable_snd).sub
          ((Lp.stronglyMeasurable θ).measurable.comp measurable_fst)))).aestronglyMeasurable
    (‖a‖ * P.phaseBound) (hbound.mono fun z hz => by
      change ‖a z * P.phase (θ z.2 - θ z.1)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul hz (P.phase_bounded _) (norm_nonneg _) (norm_nonneg _))).toLp _

def velocity (P : Coupling) (ω θ : Linfty μ) (a : Linfty (μ.prod μ)) : Linfty μ :=
  ω + rowIntegral (interaction P θ a)

/-- The backward orbit on the selected slow graph, in the original coordinates
of equations (4.3)–(4.4). Boundedness eliminates the homogeneous fast solution
in the variation-of-constants formula at −∞. The exponential kernel has mass
one, so the fast orbit has norm at most the bound on the target coupling. -/
def IsReducedPath (P : Coupling) (ε : ℝ) (ω x : Linfty μ)
    (θ : ℝ → Linfty μ) (a : ℝ → Linfty (μ.prod μ)) : Prop :=
  Continuous θ ∧ Continuous a ∧
  (∀ t ≤ 0, ‖a t‖ ≤ P.targetBound) ∧
  (∀ t ≤ 0, a t = ∫ s in Iic t,
    (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • targetWeights P (θ s)) ∧
  (∀ t ≤ 0, θ t = x + ∫ s in (0 : ℝ)..t, velocity P ω (θ s) (a s))

/-- Normalized Lebesgue measure on the label interval. -/
abbrev labelMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance labelMeasure_probability : IsProbabilityMeasure labelMeasure where
  measure_univ := by
    change (volume.restrict (Icc (0 : ℝ) 1)) univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

abbrev Phase := Linfty labelMeasure

abbrev Weights := Linfty (labelMeasure.prod labelMeasure)

/-- Equal-cell label, with the point 1 assigned to the last of the cells. -/
def cell (n : ℕ) (u : ℝ) : ℕ := min n ⌊(n + 1 : ℝ) * u⌋₊

def StepPhase (n : ℕ) (x : Phase) : Prop :=
  ∃ values : ℕ → ℝ, ∀ᵐ u ∂labelMeasure, x u = values (cell n u)

def StepWeights (n : ℕ) (a : Weights) : Prop :=
  ∃ values : ℕ → ℕ → ℝ, ∀ᵐ uv ∂(labelMeasure.prod labelMeasure),
    a uv = values (cell n uv.1) (cell n uv.2)

/-- A finite reduction is the bounded backward solution in the invariant
space of equal-cell step fields, with the finite phase and frequency embedded as steps. -/
def IsFiniteReducedPath (P : Coupling) (n : ℕ) (ε : ℝ) (ω x : Phase)
    (θ : ℝ → Phase) (a : ℝ → Weights) : Prop :=
  IsReducedPath P ε ω x θ a ∧ ∀ t ≤ 0, StepPhase n (θ t) ∧ StepWeights n (a t)

/-- Smooth periodic couplings with all derivatives bounded, as in Conjecture 6.1. -/
def Coupling.Regular (P : Coupling) : Prop :=
  Function.Periodic P.phase (2 * Real.pi) ∧
  (∀ y, Function.Periodic (fun x => P.target (x, y)) (2 * Real.pi)) ∧
  (∀ x, Function.Periodic (fun y => P.target (x, y)) (2 * Real.pi)) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P.phase ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P.target ∧
  (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k P.phase x‖ ≤ M) ∧
  (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k P.target x‖ ≤ M)

/-- Conjecture 6.1 of arXiv:2606.12607. The limit of the finite reduced
vector fields agrees with the continuum reduction to every order in ε. -/

theorem main :
    ∀ (P : Coupling), P.Regular → ∀ (ω x : Phase) (ωN xN : ℕ → Phase),
    (∀ n, StepPhase n (ωN n)) → (∀ n, StepPhase n (xN n)) →
    Tendsto ωN atTop (𝓝 ω) → Tendsto xN atTop (𝓝 x) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (θ : ℝ → Phase) (a : ℝ → Weights)
        (θN : ℕ → ℝ → Phase) (aN : ℕ → ℝ → Weights),
        IsReducedPath P ε ω x θ a →
        (∀ n, IsFiniteReducedPath P n ε (ωN n) (xN n) (θN n) (aN n)) →
        ∃ v : Phase, Tendsto (fun n => velocity P (ωN n) (xN n) (aN n 0)) atTop (𝓝 v) ∧
          ‖v - velocity P ω x (a 0)‖ ≤ C * ε ^ (k + 1) := by
  sorry

end OMA.S_arxiv_2606_12607
