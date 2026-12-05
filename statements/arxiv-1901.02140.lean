import Mathlib

/-!
# The quadratic region for Seshadri test pairs

Łucja Farnik, Krishna Hanumanthu, Jack Huizenga, David Schmitz, and Tomasz Szemberg,
*Rationality of Seshadri constants on general blow ups of ℙ²*, Lemma 4.4.
https://arxiv.org/abs/1901.02140

The degree and multiplicities encode the curve class in Definition 4.2. The
dimension inequality (∗∗) is written with both sides multiplied by two.
The two test-pair inequalities force the average multiplicity and the moving
multiplicity into the region Ω.
-/

namespace OMA.S_arxiv_1901_02140

open scoped BigOperators

noncomputable def quadratic (r μ m t : ℝ) : ℝ :=
  (r ^ 2 / μ ^ 2 - r) * m ^ 2 + 2 * r * Real.sqrt (μ ^ 2 - r) / μ ^ 2 * m * t -
    r / μ ^ 2 * t ^ 2 + (3 * r / μ - r) * m +
    (3 * Real.sqrt (μ ^ 2 - r) / μ - 1) * t + 6

theorem main :
    ∀ (r d t : ℕ) (m : Fin r → ℕ) (μ : ℝ),
    10 ≤ r → Real.sqrt (r : ℝ) < μ → 2 ≤ d → 1 ≤ t → t < d →
    (μ * (d : ℝ) - ∑ i, (m i : ℝ)) / (t : ℝ) ≤ Real.sqrt (μ ^ 2 - r) →
    max ((t : ℝ) * ((t : ℝ) + 1) - 4) 0 <
      ((d : ℝ) + 2) * ((d : ℝ) + 1) - (∑ i, (m i : ℝ) * ((m i : ℝ) + 1)) →
    let avg : ℝ := (∑ i, (m i : ℝ)) / (r : ℝ)
    1 ≤ (t : ℝ) ∧ 0 ≤ avg ∧ 0 < quadratic r μ avg t := by
  sorry

end OMA.S_arxiv_1901_02140
