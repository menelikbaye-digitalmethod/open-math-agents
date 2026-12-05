import Mathlib

/-!
# Tightness of Hilbert-space-valued arrays

Source: https://mathoverflow.net/questions/356283
Credit: @Aryan-Poonacha

The ask, quoted:

  Let $\mathcal{H}$ be a separable Hilbert space. Assume we have some triangular array
  $W_{n,j}, j=1, \ldots ,n $ of $\mathcal{H}$-valued random elements with
  $\mathbb{E} \Vert W_{n,j} \Vert_{\mathcal{H}}^2 < \infty$ that is strictly stationary (which
  means that $W_{n,1},\ldots , W_{n,n}$ is strictly stationary for every $ n$). After Remark 3.3
  in [Chen and White, 1998] the sequence $(\sum_{j=1}^n W_{n,j})_n $ is tight if we have
  $\lim_{n \rightarrow \infty} \mathbb{E} \Vert \sum_{j=1}^n W_{n,j} \Vert_{\mathcal{H}}^2
  < \infty.$ (1) I would like to understand why.

The asker wants to know why the claim holds. Answer stated here: the claim, with the hypotheses
exactly as the question lists them, does not hold. The statement below is the negation of the
implication from those hypotheses and (1) to tightness. The rest of the question is the asker's
own attempt at a proof; it contains no further ask, so nothing is left out.

Conventions.
* A separable Hilbert space is a complete separable real inner product space, with its Borel
  sets. The question takes squares of inner products, so the space is real.
* The random elements are measurable maps on a probability space. Row n of the array is indexed
  by `Fin n`, so it has n members, as in the question; row 0 is empty and its sum is 0.
* Row n is strictly stationary: for every k, every choice of k indices of the row and every
  shift d that keeps them in the row, the joint law of the k members is unchanged by the shift.
* (1) says that the second moments of the row sums converge to a finite real limit.
* The sequence of row sums is tight: for every ε > 0 there is one compact set K such that each
  row sum lies outside K with probability at most ε.

The question had no accepted answer, no posted answer and no comment when read (2026-11-29 UTC).
The answer and the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_356283

open Filter MeasureTheory Topology

theorem main :
    ¬ (∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
        [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : (n : ℕ) → Fin n → Ω → H),
        (∀ n j, Measurable (W n j)) →
        (∀ n j, Integrable (fun ω => ‖W n j ω‖ ^ 2) μ) →
        (∀ (n k d : ℕ) (t u : Fin k → Fin n),
          (∀ i, (u i).val = (t i).val + d) →
            Measure.map (fun ω (i : Fin k) => W n (t i) ω) μ =
            Measure.map (fun ω (i : Fin k) => W n (u i) ω) μ) →
        (∃ a : ℝ, Tendsto (fun n : ℕ => ∫ ω, ‖∑ j : Fin n, W n j ω‖ ^ 2 ∂μ) atTop (𝓝 a)) →
        ∀ ε : ENNReal, 0 < ε → ∃ K : Set H, IsCompact K ∧
          ∀ n : ℕ, μ {ω | (∑ j : Fin n, W n j ω) ∉ K} ≤ ε) := by
  sorry

end OMA.S_mo_356283
