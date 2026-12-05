import Mathlib

/-!
# Logarithms of ratios of squarefree numbers

Source: https://mathoverflow.net/questions/157366
Credit: @petepp2

Let `a₁, …, a_N` (`N = 2^M`) be the divisors of the product `p₁ ⋯ p_M` of the first `M` primes,
i.e. the squarefree numbers built from these primes. The trivial bound for
`∑_{m ≠ n} 1 / |log(a_m / a_n)|` is about `exp(log N · log log N)`. Is there a polynomial bound
`C N^C`?

We state the positive answer.
-/

namespace OMA.S_mo_157366

/-- The product of the first `M` primes. -/
noncomputable def primorial' (M : ℕ) : ℕ := ∏ i ∈ Finset.range M, Nat.nth Nat.Prime i

/-- The sum `∑_{m ≠ n} 1 / |log(a_m / a_n)|` over divisors of `P_M`. -/
noncomputable def S (M : ℕ) : ℝ :=
  ∑ a ∈ (primorial' M).divisors, ∑ b ∈ (primorial' M).divisors.erase a,
    1 / |Real.log a - Real.log b|

/-- MathOverflow 157366: the sum is bounded polynomially in `N = 2^M`. -/
theorem main : ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → S M ≤ C * ((2 : ℝ) ^ M) ^ C := by
  sorry

end OMA.S_mo_157366
