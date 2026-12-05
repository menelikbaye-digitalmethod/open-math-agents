import Mathlib

/-!
# Coefficients of the rising factorial polynomial

James Freitag, Omar León Sánchez and Wei Li, *Effective definability of Kolchin
polynomials*, the coefficient bound in the proof of Proposition 2.5.
https://arxiv.org/abs/1806.02060

For a positive integer m, each coefficient of (t + 1) ⋯ (t + m) is at most
2^(m − 1) m!. The paper uses this bound when passing from the binomial basis
of a Kolchin polynomial to the monomial basis.
-/

namespace OMA.S_arxiv_1806_02060

open Polynomial

noncomputable def rising : ℕ → ℕ[X]
  | 0 => 1
  | m + 1 => rising m * (X + C (m + 1))

theorem main : ∀ m : ℕ, 0 < m → ∀ j : ℕ,
    (rising m).coeff j ≤ 2 ^ (m - 1) * m.factorial := by
  sorry

end OMA.S_arxiv_1806_02060
