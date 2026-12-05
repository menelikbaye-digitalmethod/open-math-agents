import Mathlib

/-!
# Constant-step cases of the Collatz cycle quotient

Source: https://math.stackexchange.com/questions/2944333
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question gives a rational expression in the partial sums of the positive exponents
and asks when it can be a positive integer. We formalize its two explicitly discussed
constant-exponent cases, where all exponents are one or all are two. In these cases the
partial sum before term i is e*i with i counted from zero. Each displayed denominator
is nonzero for a positive number of terms.
-/

namespace OMA.S_mse_2944333

def constantQuotient (e k : ℕ) : ℚ :=
  (∑ i ∈ Finset.range k, (2 : ℚ) ^ (e * i) * 3 ^ (k - 1 - i)) /
    ((2 : ℚ) ^ (e * k) - 3 ^ k)

theorem main : ∀ k : ℕ, 0 < k →
    constantQuotient 1 k = -1 ∧ constantQuotient 2 k = 1 := by
  sorry

end OMA.S_mse_2944333