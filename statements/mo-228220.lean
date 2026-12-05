import Mathlib

/-!
# Monotone self-maps of a chain, the unary case

The question asks for the number of `k`-ary monotone maps from `{1, ..., n+1}` to itself
(`{1, ..., n+1}^k` with the product order) and reports that for `k = 1` (letting `n` vary) the
numbers are given by OEIS A001700, i.e. the central-type binomial coefficients `C(2n+1, n)`.

This file formalizes that unary case for `0 ≤ n ≤ 4`: the number of monotone (weakly increasing)
maps `Fin (n+1) → Fin (n+1)` equals `C(2n+1, n)`. The general `k ≥ 2` counts, which are the
question's actual subject, and the unary case for all `n`, are not formalized.

Source: https://mathoverflow.net/questions/228220
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_228220

theorem main : ∀ n ∈ Finset.range 5,
    ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
        (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)).card = (2 * n + 1).choose n := by
  sorry

end OMA.S_mo_228220
