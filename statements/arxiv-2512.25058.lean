import Mathlib

/-!
# Parity-split thresholds as a single minimum of rounded bounds

Source: https://arxiv.org/abs/2512.25058, Lemma 7.1 (Laura Casabella and Alessio Sammartano,
"The variety of orthogonal frames")

Let e₀ (the paper's epsilon_even) and e₁ (the paper's epsilon_odd) be real numbers with
|e₀ - e₁| ≤ 1, and let d ≥ 2 be an integer.

(1) d ≥ min(2⌈e₀/2⌉, 2⌈(e₁ - 1)/2⌉ + 1) holds if and only if d ≥ e₀ when d is even, and
    d ≥ e₁ when d is odd.
(2) d ≥ min(2⌊e₀/2⌋ + 2, 2⌊(e₁ + 1)/2⌋ + 1) holds if and only if d > e₀ when d is even, and
    d > e₁ when d is odd.

Modelling notes: the phrase (equivalent to A if d is even, to B if d is odd) is rendered as
the conjunction (Even d → A) ∧ (Odd d → B). Both parts of the lemma are stated, as one
conjunction. This is the arithmetic lemma the paper uses to rewrite its parity-dependent
dimension thresholds as the closed formulas for its main theorems; those theorems themselves
are not what is stated here.
-/

namespace OMA.S_arxiv_2512_25058

theorem main : ∀ e₀ e₁ : ℝ, |e₀ - e₁| ≤ 1 → ∀ d : ℤ, 2 ≤ d →
    (min (2 * ⌈e₀ / 2⌉) (2 * ⌈(e₁ - 1) / 2⌉ + 1) ≤ d ↔
        (Even d → e₀ ≤ (d : ℝ)) ∧ (Odd d → e₁ ≤ (d : ℝ))) ∧
    (min (2 * ⌊e₀ / 2⌋ + 2) (2 * ⌊(e₁ + 1) / 2⌋ + 1) ≤ d ↔
        (Even d → e₀ < (d : ℝ)) ∧ (Odd d → e₁ < (d : ℝ))) := by
  sorry

end OMA.S_arxiv_2512_25058
