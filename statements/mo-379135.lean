import Mathlib

/-!
# Compositeness via the Jacobi symbol for n = 2^N - 1: the initial list of N

For `B = 2` let `n = (B^N - 1)/(B - 1) = 2^N - 1`, which is `≡ 3 (mod 4)` for `N ≥ 2`. The question
considers the two cases in which `n` is detected to be composite by the symbol of `±N` modulo `n`:
`N ≡ 1 (mod 4)` and `(-N | n) = 1`, or `N ≡ 3 (mod 4)` and `(N | n) = 1` (Kronecker symbol; for the
odd positive modulus `n` it equals the Jacobi symbol used here). It states that for `B = 2` the
values of `N` for which this happens start `15, 33, 39, 51, 55, 65`.

This file formalizes that initial segment: for `2 ≤ N ≤ 68`, one of the two cases occurs exactly
when `N ∈ {15, 33, 39, 51, 55, 65}` (the next such `N` is `69`, so the list is complete up to `68`).
The general facts about the cases (quadratic residuosity, Gauss sums, factorization properties)
and the question about factorizations are not formalized.

Source: https://mathoverflow.net/questions/379135
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_379135

theorem main :
    ∀ N : ℕ, 2 ≤ N → N ≤ 68 →
      (((N % 4 = 1 ∧ jacobiSym (-(N : ℤ)) (2 ^ N - 1) = 1) ∨
        (N % 4 = 3 ∧ jacobiSym (N : ℤ) (2 ^ N - 1) = 1)) ↔
        N ∈ [15, 33, 39, 51, 55, 65]) := by
  sorry

end OMA.S_mo_379135
