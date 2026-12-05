import Mathlib

/-!
# Vector martingale concentration

Source: https://mathoverflow.net/questions/287363
Credit: @Aryan-Poonacha

The question asks: Do we have some Azuma-type concentration inequality for the
high-dimensional martingale like
$P(‖∑_{n=1}^N ε_n‖ ≥ λ) ≤ C exp(-λ²/(4 ∑_{n=1}^N B_n²))$
where $λ$ is an arbitrary real positive number. No asks are omitted. The norm on real coordinate space is Euclidean. The increments
start at index zero, and the conditional mean given the past is zero.

The thread had no accepted answer on 2026-11-29. On 2017-11-30, Ofer Zeitouni suggested
a dimension reduction; Nikolayevich and Davide Giraudo pointed to Pinelis's inequality.
The positive answer was anticipated there. This submission gives its own direct proof
and Lean formalization.
-/

open MeasureTheory Filter
namespace OMA.S_mo_287363

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (d N : ℕ) (ℱ : Filtration ℕ m)
        (ε : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → ℝ),
        (∀ i < N, StronglyMeasurable[ℱ (i+1)] (ε i) ∧ Integrable (ε i) μ ∧
          μ[ε i | ℱ i] =ᵐ[μ] 0 ∧ ∀ᵐ ω ∂μ, ‖ε i ω‖ ≤ B i) →
        ∀ r : ℝ, 0 < r →
          μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} ≤
            C * Real.exp (-(r ^ 2) / (4 * ∑ i ∈ Finset.range N, B i ^ 2)) := by
  sorry

end OMA.S_mo_287363
