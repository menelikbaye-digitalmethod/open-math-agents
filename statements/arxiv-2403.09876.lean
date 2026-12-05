import Mathlib

/-!
# Positive-time zeros of the heat polynomials

Sigurd Angenent, Evan Patrick Davis, Ellie DeCleene, Paige Ellingson, and
Ziheng Feng, *Which shapes can appear in a Curve Shortening Flow Singularity?*,
Lemma 6.2, positive-time zero classification, https://arxiv.org/abs/2403.09876.

The polynomial is the finite sum in (6.2.1), with the falling factorial
written as a factorial quotient. At positive time its real zero set is
empty for even degree and the singleton origin for odd degree.
-/

namespace OMA.S_arxiv_2403_09876

open scoped BigOperators

noncomputable def heatPolynomial (m : ℕ) (t x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m / 2 + 1),
    (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) *
      x ^ (m - 2 * k) * t ^ k

theorem main :
    ∀ (m : ℕ) (t : ℝ) (ht : 0 < t) (x : ℝ),
    heatPolynomial m t x = 0 ↔ Odd m ∧ x = 0 := by
  sorry

end OMA.S_arxiv_2403_09876
