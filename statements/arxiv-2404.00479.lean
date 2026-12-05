import Mathlib

/-!
# An elementary inequality for the nonlocal p-Laplacian nonlinearity

Source: https://arxiv.org/abs/2404.00479, Lemma 4.1 (Matteo Bonforte and Ariel Salort,
"Sharp regularity estimates for 0-order p-Laplacian evolution problems")

Given a real exponent p ≥ 2, for all real numbers a, b ≥ 0 one has
a^(p-1) - |a-b|^(p-2) (a-b) ≤ (p-1) max(a^(p-2), b^(p-2)) b.
The paper uses this pointwise bound to derive its smoothing estimate (Theorem 4.2).

Modelling notes: p, a, b are real and all powers are real powers (`Real.rpow`). With the Mathlib
convention 0^0 = 1 the statement also covers the boundary cases p = 2 and a = 0 or b = 0, where it
agrees with the usual reading. This is the paper's auxiliary Lemma 4.1 exactly as stated there, not
one of its regularity theorems.
-/

namespace OMA.S_arxiv_2404_00479

theorem main : ∀ p a b : ℝ, 2 ≤ p → 0 ≤ a → 0 ≤ b →
    a ^ (p - 1) - |a - b| ^ (p - 2) * (a - b) ≤
      (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b := by
  sorry

end OMA.S_arxiv_2404_00479
