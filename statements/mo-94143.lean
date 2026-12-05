import Mathlib

/-!
# The s = 1 case of the infinite sum of products
The question considers, for a fixed integer `s`, the sum
`∑_{k ≥ 0} ∏_{l=1}^k [1 - (1 - 2^{-l})^s]`, and states that for `s = 1` this is the
series `∑ 2^{-k(k+1)/2}`. This file formalizes exactly that stated special case
`s = 1`: for every `k` the `k`-th term (the product over `l = 1..k`) equals
`2^{-k(k+1)/2}`, and the series is summable. It does not address lower bounds or
other values of `s`.

Source: https://mathoverflow.net/questions/94143

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_94143

theorem main :
    (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := by sorry

end OMA.S_mo_94143
