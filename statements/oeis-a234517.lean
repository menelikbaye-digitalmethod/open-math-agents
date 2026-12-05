import Mathlib

/-!
# OEIS A234517

A234517 lists the integers `k > 1` for which no later integer has a larger divisor-sum
exponent. Its first three terms are 2, 4 and 6. The conjecture compares the remaining
terms with the successive record values in A234516. Both lists are strictly increasing,
so they differ exactly when their sets of values differ.

A234516 orders the composite numbers by decreasing alpha. We use increasing numerical
order for ties, following the stable sort in the OEIS program. Thus a larger composite
can precede `k` precisely when its alpha is strictly greater.

Sources: https://oeis.org/A234517 and https://oeis.org/A234516
Credit: @strickvl
-/

namespace OMA.S_oeis_a234517

noncomputable def exponent (n : ℕ) : ℝ :=
  Real.log (ArithmeticFunction.sigma 1 n : ℝ) / Real.log n

noncomputable def alpha (n : ℕ) : ℝ :=
  Real.log ((ArithmeticFunction.sigma 1 n : ℝ) / ((n : ℝ) + 1)) / Real.log n

def composite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

theorem main :
    {k : ℕ | 6 < k ∧ ∀ m ≥ k, exponent m ≤ exponent k} ≠
      {k : ℕ | composite k ∧ ∀ m > k, composite m → alpha m ≤ alpha k} := by
  sorry

end OMA.S_oeis_a234517
