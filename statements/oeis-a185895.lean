import Mathlib

/-!
# Gauss congruences for the coefficients of ∏ (1 - x^k/k!)

Source: https://oeis.org/A185895
Conjecture: Peter Bala (Mar 17 2022), Conjecture 3 of the entry

A185895 is the sequence with exponential generating function ∏_{k ≥ 1} (1 - x^k/k!):
1, -1, -1, 2, 3, ... . Bala conjectures that it satisfies the Gauss congruences
a(n p^k) ≡ a(n p^(k-1)) (mod p^k) for every prime p and all positive integers n and k.

The coefficient of x^n/n! only involves the factors with k ≤ n, so a(n) is n! times the
coefficient of X^n in the polynomial ∏_{k=1}^{n} (1 - X^k/k!). This value is an integer; the
definition takes its floor to land in ℤ. The definitions follow those of
`FormalConjectures/OEIS/185895.lean` in google-deepmind/formal-conjectures (Apache-2.0).
-/

namespace OMA.S_oeis_a185895

open Polynomial

/-- The finite polynomial approximation `∏ k ∈ [1,n], (1 - X^k / k!)`. -/
noncomputable def P (n : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - C (1 / (k.factorial : ℚ)) * X ^ k)

/-- The signed sequence with exponential generating function `∏_{k≥1} (1 - x^k/k!)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 1
  else (coeff (P n) n * (n.factorial : ℚ)).floor

/-- **Bala's Conjecture 3 for A185895**: the Gauss congruences. -/
theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (n k : ℕ), 0 < n → 0 < k →
      a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ k] := by
  sorry

end OMA.S_oeis_a185895
