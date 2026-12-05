import Mathlib

/-!
# A trace identity for `q = exp(πi/2ⁿ)`

Source: https://arxiv.org/abs/2008.13149, the lemma stated right after the proposition
`[SᵐV : 𝟙] = 0` for `m` odd and `= 1` for `m` even, `[SV : 𝟙] = 2ⁿ⁻¹` (case `p = 2`) (David Benson
and Pavel Etingof, "On cohomology in symmetric tensor categories in prime characteristic").

For `n ≥ 1` and `q = exp(πi/2ⁿ)` the lemma reads
`(1/2ⁿ⁻¹) Tr((1 + z^(2ⁿ)) / ((1 - q z)(1 - q⁻¹ z))) = (1 - z^(2ⁿ))/(1 - z²) = ∑_{j=0}^{2ⁿ⁻¹-1} z^(2j)`.
As in the paper's proof, the trace is written out as the sum over the `2ⁿ⁻¹` conjugates
`q^(2k-1)`, `k = 1, …, 2ⁿ⁻¹`; here the index is shifted to `k = 0, …, 2ⁿ⁻¹ - 1` and the conjugate
is `q^(2k+1)`. The paper treats both sides as rational functions of `z`; here `z` is a complex
number with `z^(2ⁿ) ≠ -1`, which is exactly the condition that no denominator `1 - q^(±(2k+1)) z`
vanishes, and the middle expression is stated where it is defined (`z² ≠ 1`).

Not stated: the paper's main conjecture (the Ext algebra of `Ver_{p^{n+1}}` is `𝓔ₙ(p)`), and the
representation-theoretic multiplicity statement this lemma is used for.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2008_13149

/-- For `n ≥ 1` and `q = exp(πi/2ⁿ)`, every complex `z` with `z^(2ⁿ) ≠ -1` satisfies
`(1/2ⁿ⁻¹) ∑_{k<2ⁿ⁻¹} (1 + z^(2ⁿ)) / ((1 - q^(2k+1) z)(1 - q^-(2k+1) z)) = ∑_{j<2ⁿ⁻¹} z^(2j)`,
and, when `z² ≠ 1`, also `(1 - z^(2ⁿ))/(1 - z²) = ∑_{j<2ⁿ⁻¹} z^(2j)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, z ^ (2 ^ n) ≠ -1 →
    (1 / (2 ^ (n - 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (n - 1)),
        (1 + z ^ (2 ^ n)) /
          ((1 - Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1) * z) *
            (1 - (Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1))⁻¹ * z)) =
      ∑ j ∈ Finset.range (2 ^ (n - 1)), z ^ (2 * j) ∧
    (z ^ 2 ≠ 1 → (1 - z ^ (2 ^ n)) / (1 - z ^ 2) =
      ∑ j ∈ Finset.range (2 ^ (n - 1)), z ^ (2 * j)) := by
  sorry

end OMA.S_arxiv_2008_13149
