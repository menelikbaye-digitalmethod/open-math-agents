import Mathlib

/-!
# Pre-period of the row polynomials of A340882 modulo N

Source: https://oeis.org/A340882
Conjecture: Peter Bala (February 2021)

For an integer q put x = 1 + q. The FORMULA line of A340882 defines the row polynomial
R(n,q) = Sum_{k = 0..n-1} x^(k^2) * Product_{j = k+1..n-1} (x^(2*j) - 1), for n ≥ 1.
Bala's conjecture: "For fixed integers q and N, the sequence mod(R(n,q),N)n>=1 is either purely
periodic or periodic with a pre-period 1." Here N ≥ 1 is the modulus. Purely periodic means
there is a period L ≥ 1 with R(n + L, q) ≡ R(n, q) (mod N) for every n ≥ 1; periodic with
pre-period 1 means the same for every n ≥ 2. The definition of R follows the Apache-2.0
formalization of Wentao Li (github.com/VictorLiwentao/fc-palomar-proofs, `OeisA340882`).
-/

namespace OMA.S_oeis_a340882

open Finset

/-- OEIS A340882, row `n`: `R(n, q) = ∑_{k<n} x^(k²) ∏_{j=k+1}^{n-1} (x^(2j) - 1)` with
`x = 1 + q`. -/
def R (n : ℕ) (q : ℤ) : ℤ :=
  ∑ k ∈ range n, (1 + q) ^ (k ^ 2) * ∏ j ∈ Ico (k + 1) n, ((1 + q) ^ (2 * j) - 1)

/-- **Bala's conjecture for A340882**: for all integers `q` and `N ≥ 1`, the sequence
`R(n, q) mod N` (`n ≥ 1`) is purely periodic or periodic with pre-period 1. -/
theorem main :
    ∀ (q : ℤ) (N : ℕ), 1 ≤ N →
      (∃ L ≥ 1, ∀ n ≥ 1, R (n + L) q ≡ R n q [ZMOD N]) ∨
      (∃ L ≥ 1, ∀ n ≥ 2, R (n + L) q ≡ R n q [ZMOD N]) := by
  sorry

end OMA.S_oeis_a340882
