import Mathlib

/-!
# The entropy bound on the volume of a Hamming ball

For every `n` and every `t ≤ n/2`, the number of binary words of length `n` and Hamming
weight at most `t` is at most `2^(n H(t/n))`, where `H` is the binary entropy function.

Source: https://mathoverflow.net/questions/91039
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for applications of the well-known fact
`∀ t ≤ n/2, ∑_{i=0}^t C(n,i) ≤ 2^{n H(t/n)}`; this file formalizes that stated fact itself
(not the applications, which are the open-ended part of the question).

Formalization notes:
* The sum is `∑ i ∈ range (t+1), (n.choose i : ℝ)`, and the condition `t ≤ n/2` is `2 * t ≤ n`.
* `H` is the binary entropy in bits: Mathlib's `Real.binEntropy` (natural logarithm) divided by
  `Real.log 2`, so the right side is `2 ^ (n * H(t/n))` as a real power of `2`.
* For `n = 0` (so `t = 0`) the argument `t/n` is `0/0 = 0` in Lean, `H(0) = 0` and both sides are `1`.
-/

namespace OMA.S_mo_91039

theorem main : ∀ n t : ℕ, 2 * t ≤ n →
    (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((t : ℝ) / n) / Real.log 2)) := by sorry

end OMA.S_mo_91039
