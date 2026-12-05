import Mathlib

/-!
# OEIS A005819

Number of words of length n in a certain language.

Conjecture (Duluck & Gouyou-Beauchamps):
`a(n) = -1 + Sum_{i = 1..n} (n - i + 1) * phi(i)` for `n >= 2`.
-/

namespace OMA.S_oeis_a005819

/-- Terms of A005819 (offset 1). -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else (∑ i ∈ Finset.Icc 1 n, (n - i + 1) * Nat.totient i) - 1

theorem main : ∀ n : ℕ, 2 ≤ n →
    a n + 1 = ∑ i ∈ Finset.Icc 1 n, (n - i + 1) * Nat.totient i := by
  sorry

end OMA.S_oeis_a005819
