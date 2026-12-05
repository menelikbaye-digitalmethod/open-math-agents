import Mathlib

/-!
# The binomial theorem

The question relates a generalized binomial theorem to the Grünwald-Letnikov fractional derivative.
Formalized here: the case of a natural exponent: `(x + y)ⁿ = ∑_{m ≤ n} binom(n, m) xᵐ yⁿ⁻ᵐ`.

Source: https://mathoverflow.net/questions/353539
-/

namespace OMA.S_mo_353539

theorem main : ∀ (x y : ℂ) (n : ℕ),
    (x + y) ^ n = ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * (n.choose m : ℂ) := by
  sorry

end OMA.S_mo_353539
