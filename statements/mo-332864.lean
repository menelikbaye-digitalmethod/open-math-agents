import Mathlib

/-!
# A suggestion for a superlimit

Source: https://mathoverflow.net/questions/332864
Credit: @zaileron

Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @zaileron.

The post proposes, for a polynomial sequence `n ↦ q(n)`, the superlimit `∫₀¹ q(x) dx`, and
derives from Faulhaber's formula that the superlimit of the partial sums `∑_{k=1}^{n-1} k^p`
equals `-B⁺_{p+1} / (p + 1)`, the value that the usual summation methods assign to the divergent
series `∑ k^p`. `main` states that computation: if a real polynomial `q` agrees with the partial
sums at every integer `n ≥ 1`, then `∫₀¹ q = -B⁺_{p+1} / (p + 1)`.

This is a known identity that the post itself derives (Faulhaber's formula together with
`∫₀¹ B_{p+1}(x) dx = 0`). Proving `main` checks the post's computation; it does not answer the
post's questions about superlimits.

Conventions:
* `bernoulli'` is the Bernoulli number with `B₁ = +1/2`, the post's `B⁺`.
* The partial sum `∑_{k=1}^{n-1} k^p` is `∑ k ∈ Finset.Ico 1 n, k ^ p`; for `p = 0` it is `n - 1`.
* The agreement is required only for `n ≥ 1`, as in the post; `p = 0` is included (value `-1/2`).

The post's open-ended questions (whether a superlimit can be defined beyond polynomials, and why
summation methods are common while superlimits are not) are not formalized.
-/

namespace OMA.S_mo_332864

theorem main :
    ∀ (p : ℕ) (q : Polynomial ℝ),
      (∀ n : ℕ, 1 ≤ n → q.eval (n : ℝ) = ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ p) →
      ∫ x in (0 : ℝ)..1, q.eval x = -(bernoulli' (p + 1) : ℝ) / ((p : ℝ) + 1) := by
  sorry

end OMA.S_mo_332864
