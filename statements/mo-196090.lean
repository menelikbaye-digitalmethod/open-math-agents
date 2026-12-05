import Mathlib

/-!
# Convergence in distribution of random measures

Source: https://mathoverflow.net/questions/196090

Let $M$ denote the space of real Radon measures on $\mathbb{R}$, viewed as the topological dual of
$C_c(\mathbb{R})$ equipped with either the inductive limit topology (for possibly unbounded signed
Radon measures) or the uniform norm (for bounded signed Radon measures), and endowed with the vague
topology (the weak-$*$ topology $\sigma(M, C_c(\mathbb{R}))$).

By Kallenberg (*Random Measures*, Theorem 4.2), for random positive Radon measures $\xi_n, \xi$ in
$M_+$, convergence in distribution $\xi_n \xrightarrow{d} \xi$ is equivalent to
$\xi_n(f) \xrightarrow{d} \xi(f)$ for all $f \in C_c(\mathbb{R})$.

This question asks:
1. Does the analogous characterization hold for random signed Radon measures in $M$ (in both the
   unbounded and bounded settings)?
2. Can convergence in distribution in $M$ be transferred from convergence in distribution in $M_+$
   via the Jordan decomposition $\xi_n = \xi_n^+ - \xi_n^-$?

The answers are:
1. Yes, in both the unbounded and bounded settings: every Borel probability measure on $M$ is
   vaguely tight (by Tychonoff / Banach–Alaoglu), so convergence of all 1-dimensional projections
   $\xi_n(f) \xrightarrow{d} \xi(f)$ implies convergence of all finite-dimensional projections
   (by Cramér–Wold / Lévy's continuity theorem), which implies weak convergence in
   `ProbabilityMeasure M`.
2. No: even for deterministic bounded signed measures ($\xi_n = \delta_{1/(n+1)} - \delta_0 \to 0$),
   $\delta_{\xi_n} \to \delta_0$ vaguely, whereas the Jordan positive parts satisfy
   $\xi_n^+ = \delta_{1/(n+1)} \to \delta_0 \neq 0 = 0^+$.
-/

namespace OMA.S_mo_196090

open MeasureTheory Filter Topology
open scoped CompactlySupported

/-- The space of possibly unbounded real Radon measures on `ℝ`, realized as the dual of
`C_c(ℝ, ℝ)` with the inductive limit topology (linear functionals continuous on every `C_K([-m, m])`). -/
def UnboundedRadonMeasure : Type :=
  { μ : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ //
    ∀ m : ℕ, ∃ C : ℝ, ∀ f : C_c(ℝ, ℝ),
      tsupport f ⊆ Set.Icc (-(m : ℝ)) m → |μ f| ≤ C * ‖f.toBoundedContinuousFunction‖ }

/-- The vague (weak-`*`) topology on `UnboundedRadonMeasure`. -/
instance : TopologicalSpace UnboundedRadonMeasure :=
  TopologicalSpace.induced (fun μ f => μ.1 f) Pi.topologicalSpace

/-- The Borel σ-algebra on `UnboundedRadonMeasure` for the vague topology. -/
instance : MeasurableSpace UnboundedRadonMeasure :=
  borel UnboundedRadonMeasure

instance : BorelSpace UnboundedRadonMeasure := ⟨rfl⟩

/-- Continuous evaluation map `μ ↦ μ(f)` on `UnboundedRadonMeasure`. -/
def evalUnbounded (f : C_c(ℝ, ℝ)) : C(UnboundedRadonMeasure, ℝ) :=
  ⟨fun μ => μ.1 f, (continuous_apply f).comp continuous_induced_dom⟩

/-- The space of bounded real Radon measures on `ℝ`, realized as the continuous dual of
`C_c(ℝ, ℝ)` with the uniform norm. -/
def BoundedRadonMeasure : Type :=
  { μ : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ //
    ∃ C : ℝ, ∀ f : C_c(ℝ, ℝ), |μ f| ≤ C * ‖f.toBoundedContinuousFunction‖ }

/-- The vague (weak-`*`) topology on `BoundedRadonMeasure`. -/
instance : TopologicalSpace BoundedRadonMeasure :=
  TopologicalSpace.induced (fun μ f => μ.1 f) Pi.topologicalSpace

/-- The Borel σ-algebra on `BoundedRadonMeasure` for the vague topology. -/
instance : MeasurableSpace BoundedRadonMeasure :=
  borel BoundedRadonMeasure

instance : BorelSpace BoundedRadonMeasure := ⟨rfl⟩

/-- Continuous evaluation map `μ ↦ μ(f)` on `BoundedRadonMeasure`. -/
def evalBounded (f : C_c(ℝ, ℝ)) : C(BoundedRadonMeasure, ℝ) :=
  ⟨fun μ => μ.1 f, (continuous_apply f).comp continuous_induced_dom⟩

/-- View a finite positive Borel measure on `ℝ` as a bounded real Radon measure via integration. -/
noncomputable def posToBounded (μ : Measure ℝ) [IsFiniteMeasure μ] : BoundedRadonMeasure :=
  ⟨{ toFun := fun f => ∫ x, f x ∂μ
     map_add' := fun f g =>
       integral_add (f.toBoundedContinuousFunction.integrable μ)
         (g.toBoundedContinuousFunction.integrable μ)
     map_smul' := fun c f => integral_smul c (fun x => f x) },
   ⟨(μ Set.univ).toReal, fun f => by
     calc
       |∫ x, f x ∂μ| = ‖∫ x, f x ∂μ‖ := (Real.norm_eq_abs _).symm
       _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
       _ ≤ ∫ _ : ℝ, ‖f.toBoundedContinuousFunction‖ ∂μ := by
           refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
             (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
           exact f.toBoundedContinuousFunction.norm_coe_le_norm x
       _ = (μ Set.univ).toReal * ‖f.toBoundedContinuousFunction‖ := by
           rw [integral_const, smul_eq_mul, Measure.real]⟩⟩

/-- View a finite signed Borel measure on `ℝ` as a bounded real Radon measure via its Jordan
decomposition `s = s⁺ - s⁻`. -/
noncomputable def signedToBounded (s : SignedMeasure ℝ) : BoundedRadonMeasure :=
  let j := s.toJordanDecomposition
  ⟨(posToBounded j.posPart).1 - (posToBounded j.negPart).1,
   ⟨(j.posPart Set.univ).toReal + (j.negPart Set.univ).toReal, fun f => by
     have h1 : |(posToBounded j.posPart).1 f| ≤
         (j.posPart Set.univ).toReal * ‖f.toBoundedContinuousFunction‖ := by
       rcases (posToBounded j.posPart).2 with ⟨_, _⟩
       calc
         |∫ x, f x ∂j.posPart| = ‖∫ x, f x ∂j.posPart‖ := (Real.norm_eq_abs _).symm
         _ ≤ ∫ x, ‖f x‖ ∂j.posPart := norm_integral_le_integral_norm _
         _ ≤ ∫ _ : ℝ, ‖f.toBoundedContinuousFunction‖ ∂j.posPart := by
             refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
               (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
             exact f.toBoundedContinuousFunction.norm_coe_le_norm x
         _ = (j.posPart Set.univ).toReal * ‖f.toBoundedContinuousFunction‖ := by
             rw [integral_const, smul_eq_mul, Measure.real]
     have h2 : |(posToBounded j.negPart).1 f| ≤
         (j.negPart Set.univ).toReal * ‖f.toBoundedContinuousFunction‖ := by
       calc
         |∫ x, f x ∂j.negPart| = ‖∫ x, f x ∂j.negPart‖ := (Real.norm_eq_abs _).symm
         _ ≤ ∫ x, ‖f x‖ ∂j.negPart := norm_integral_le_integral_norm _
         _ ≤ ∫ _ : ℝ, ‖f.toBoundedContinuousFunction‖ ∂j.negPart := by
             refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
               (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
             exact f.toBoundedContinuousFunction.norm_coe_le_norm x
         _ = (j.negPart Set.univ).toReal * ‖f.toBoundedContinuousFunction‖ := by
             rw [integral_const, smul_eq_mul, Measure.real]
     have htri : |(posToBounded j.posPart).1 f - (posToBounded j.negPart).1 f| ≤
         |(posToBounded j.posPart).1 f| + |(posToBounded j.negPart).1 f| := abs_sub _ _
     change |(posToBounded j.posPart).1 f - (posToBounded j.negPart).1 f| ≤ _
     linarith⟩⟩

/-- Dirac probability measure at a point of a Borel space. -/
noncomputable def diracProb {α : Type*} [MeasurableSpace α] (x : α) : ProbabilityMeasure α :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

/-- Both parts of MathOverflow #196090:
1. For sequences of random real Radon measures (both unbounded and bounded), convergence in
   distribution in the vague topology holds iff every 1-dimensional projection `ξ_n(f)` converges
   in distribution to `ξ(f)` for all `f ∈ C_c(ℝ)`.
2. Convergence in distribution on `M` cannot be transferred from `M_+` via the Jordan
   decomposition `ξ_n = ξ_n⁺ - ξ_n⁻`, as there exists a sequence of signed Radon measures
   converging vaguely (in distribution) whose Jordan positive parts do not converge vaguely to the
   Jordan positive part of the limit. -/
theorem main :
    (∀ (P : ℕ → ProbabilityMeasure UnboundedRadonMeasure)
        (P₀ : ProbabilityMeasure UnboundedRadonMeasure),
      Tendsto P atTop (𝓝 P₀) ↔
        ∀ f : C_c(ℝ, ℝ),
          Tendsto (fun n => (P n).map (evalUnbounded f).continuous.measurable.aemeasurable)
            atTop (𝓝 (P₀.map (evalUnbounded f).continuous.measurable.aemeasurable))) ∧
    (∀ (P : ℕ → ProbabilityMeasure BoundedRadonMeasure)
        (P₀ : ProbabilityMeasure BoundedRadonMeasure),
      Tendsto P atTop (𝓝 P₀) ↔
        ∀ f : C_c(ℝ, ℝ),
          Tendsto (fun n => (P n).map (evalBounded f).continuous.measurable.aemeasurable)
            atTop (𝓝 (P₀.map (evalBounded f).continuous.measurable.aemeasurable))) ∧
    (∃ (s : ℕ → SignedMeasure ℝ) (s₀ : SignedMeasure ℝ),
      Tendsto (fun n => diracProb (signedToBounded (s n)))
        atTop (𝓝 (diracProb (signedToBounded s₀))) ∧
      ¬ Tendsto (fun n => diracProb (posToBounded (s n).toJordanDecomposition.posPart))
        atTop (𝓝 (diracProb (posToBounded s₀.toJordanDecomposition.posPart)))) := by
  sorry

end OMA.S_mo_196090
