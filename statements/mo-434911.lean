import Mathlib

/-!
# A closed form for a(2^m (2^n - 1)) for the sequence A329369

The question defines `q(n)` (the number of trailing zeros of `n` in binary, OEIS A007814) by
`q(2n+1) = 0`, `q(2n) = q(n) + 1`, and the sequence `a(n)` (OEIS A329369) by
`a(0) = 1`, `a(2n+1) = a(n)`, `a(2n) = a(n) + a(n - 2^{q(n)}) + a(2n - 2^{q(n)})`.
It then recalls the known identity (Ehrenborg and Steingrimsson)
`a(2^m (2^n - 1)) = ∑_{i=1}^{n+1} i! i^m S(n+1, i) (-1)^{n-i+1}`
with `S` the Stirling numbers of the second kind.

This file formalizes this known identity for the finite range `0 ≤ m ≤ 4`, `0 ≤ n ≤ 4`
(the general identity and the question's conjectured formula for
`a(2^m (2^n - 2^p - 1))` are not formalized). The functions `q` and `a` are taken as arbitrary
functions satisfying the stated defining equations (the recursion for `q` is only used for
arguments `n ≥ 1`, where `a(2n)` needs it, since `q(0)` is not defined by the question); they are
thereby uniquely determined on the arguments that matter.

Source: https://mathoverflow.net/questions/434911
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_434911

theorem main : ∀ q a : ℕ → ℕ,
    (∀ n, q (2 * n + 1) = 0) → (∀ n, 1 ≤ n → q (2 * n) = q n + 1) →
    a 0 = 1 → (∀ n, a (2 * n + 1) = a n) →
    (∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n)) →
    ∀ m ∈ Finset.range 5, ∀ n ∈ Finset.range 5,
      (a (2 ^ m * (2 ^ n - 1)) : ℤ) =
        ∑ j ∈ Finset.range (n + 1),
          ((j + 1).factorial : ℤ) * ((j : ℤ) + 1) ^ m *
            (Nat.stirlingSecond (n + 1) (j + 1) : ℤ) * (-1) ^ (n - j) := by
  sorry

end OMA.S_mo_434911
