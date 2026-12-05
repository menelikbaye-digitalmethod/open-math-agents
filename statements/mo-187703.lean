import Mathlib

/-!
# Donsker's theorem for triangular arrays

Source: https://mathoverflow.net/questions/187703
Credit: @jaredwilder

READING CHOICES:
- The question posits iid real random variables with a smooth probability density.
- SmoothLaw formalizes a nonnegative C-infinity Lebesgue density.
- n samples are modeled exactly by the product measure of n copies of mu.
- F_X(x) is mu(Iic x), including the equality in the source's indicator.
- n^alpha is a real power; alpha is quantified over all positive reals.
- The time parameter t is nonnegative, as for standard Brownian motion.
- At each fixed time t the proposed limit B(t) is Gaussian N(0,t).
- The source asks for process convergence, which implies these marginal
  convergence claims. Refuting even the necessary marginal convergence
  is a disproof of the full proposed process convergence.
- The zero-index n=0 is harmless because the limit is along n→infinity.
-/

namespace OMA.S_mo_187703

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

def SmoothLaw (μ : Measure ℝ) : Prop :=
  ∃ pdf : ℝ → ℝ,
    ContDiff ℝ (⊤ : WithTop ℕ∞) pdf ∧
    (∀ x, 0 ≤ pdf x) ∧
    μ = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (pdf x))

noncomputable def empirical (n : ℕ) (α t : ℝ) (μ : Measure ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (n:ℝ) ^ (2*α) *
    ((∑ i : Fin n, if x i ≤ t * (n:ℝ)^(-α) then (1:ℝ) else 0) / (n:ℝ) -
      (μ (Set.Iic (t * (n:ℝ)^(-α)))).toReal)

noncomputable def empiricalLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) (α t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(Measure.pi (fun _ : Fin n => μ)).map (empirical n α t μ),
   Measure.isProbabilityMeasure_map (show AEMeasurable (empirical n α t μ)
       (Measure.pi (fun _ : Fin n => μ)) from (by
         apply Measurable.aemeasurable
         unfold empirical
         have hsum : Measurable (fun x : Fin n → ℝ =>
             ∑ i : Fin n, if x i ≤ t * (n:ℝ)^(-α) then (1:ℝ) else 0) := by
           apply Finset.measurable_sum
           intro i hi
           exact Measurable.ite
             (measurableSet_le (measurable_pi_apply i) measurable_const)
             measurable_const measurable_const
         exact (hsum.div_const _ |>.sub measurable_const).const_mul _
       ))⟩

noncomputable def brownianMarginal (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal t), inferInstance⟩

theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], SmoothLaw μ →
      ∀ α : ℝ, 0 < α →
        ∀ t : ℝ, 0 ≤ t →
          Tendsto (fun n : ℕ => empiricalLaw μ n α t) Filter.atTop
            (𝓝 (brownianMarginal t)) := by
  sorry

end OMA.S_mo_187703
