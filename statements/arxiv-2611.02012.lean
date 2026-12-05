import Mathlib

/-!
# Fixed randomization gives positive limiting exposure to both treatments

Source: https://arxiv.org/abs/2611.02012
Credit: @marcusbuffett

The two-treatment allocation theorem (3.4) under the response-stream strong law
of Theorem 7.7. Counts exclude the common initial sample of size m. U is the
randomizer for each new assignment. Its threshold indicators have the Bernoulli
law of independent uniforms. Pairwise independence at each rational cutoff
suffices. M j k is the empirical mean of arm j after k responses.
-/

namespace OMA.S_arxiv_2611_02012
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable def hit (u q : ℝ) : ℝ := if u < q then 1 else 0

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Ω → ℝ) (M : Bool → ℕ → Ω → ℝ) (θ : Bool → ℝ)
    (G : ℝ → ℝ) (m : ℕ) (N : Bool → ℕ → Ω → ℕ),
    0 < m → θ false < θ true → Monotone G → (∀ x, 0 < G x ∧ G x < 1) →
    ContinuousAt G (θ true - θ false) →
    (∀ q : ℚ, 0 < q → q < 1 →
      let X := fun i ω => hit (U i ω) q
      Integrable (X 0) μ ∧ Pairwise (fun i j => IndepFun (X i) (X j) μ) ∧
      (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧ (∫ ω, X 0 ω ∂μ) = (q : ℝ)) →
    (∀ᵐ ω ∂μ, ∀ j, Tendsto (fun k => M j k ω) atTop (𝓝 (θ j))) →
    (∀ᵐ ω ∂μ, ∀ n,
      let prob := fun i => G (M true (m + N true i ω) ω - M false (m + N false i ω) ω)
      (N true n ω : ℝ) = ∑ i ∈ Finset.range n, hit (U i ω) (prob i) ∧
      N true n ω + N false n ω = n) →
    ∀ᵐ ω ∂μ,
      let g := G (θ true - θ false)
      Tendsto (fun n => (N true n ω : ℝ) / n) atTop (𝓝 g) ∧
      Tendsto (fun n => (N false n ω : ℝ) / n) atTop (𝓝 (1-g)) ∧
      0 < 1-g := by sorry

end OMA.S_arxiv_2611_02012
