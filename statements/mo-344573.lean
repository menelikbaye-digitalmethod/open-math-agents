import Mathlib

/-!
# Product of sines as a signed sum of sines

Question: a product `prod_{j=1}^N sin a_j` of sines of arbitrary real numbers is to be rewritten as a
sum of sines. The question recalls the standard formula obtained from the product-to-sum rules,
`prod_j sin a_j = 2^(1-N) * sum_{s_2,...,s_N = +-1} (prod_j s_j) * sin(a_1 + sum_j s_j a_j + pi (1-N)/2)`,
and asks how to make use of it.

Formalized here: this recalled identity itself, for all `N >= 1` (written `N = n + 1`, with the
sign pattern `s_2,...,s_N` indexed by `Fin n` and the angles `a 0, ..., a n`), over the reals.
A `true` entry of the pattern means `s = +1`, a `false` entry `s = -1`. The question's actual
request (a form of the sum that is easy to resum over `p` when `a_j = p b_j + c_j`) is NOT formalized.

Source: https://mathoverflow.net/questions/344573
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_344573

theorem main : ∀ (n : ℕ) (a : ℕ → ℝ),
    ∏ j ∈ Finset.range (n + 1), Real.sin (a j)
      = 1 / 2 ^ n * ∑ σ : Fin n → Bool,
          (∏ i : Fin n, (if σ i then (1 : ℝ) else -1)) *
            Real.sin (a 0 + ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a (i.val + 1)
              + Real.pi * (1 - ((n + 1 : ℕ) : ℝ)) / 2) := by
  sorry

end OMA.S_mo_344573
