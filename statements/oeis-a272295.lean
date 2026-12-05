import Mathlib.Data.Nat.Factors
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# OEIS A272295: Completely multiplicative sequence `v` and Möbius-square sum conjecture

Source: https://oeis.org/A272295
Author: Dimitris Valianatos, Apr 24 2016

Name (OEIS A272295, offset 0):
  `a(n) = v(2*n+1)`, where `v` is a completely multiplicative sequence defined by `v(2) = 0`
  and for prime `p >= 3`:
  - `v(p^e) = ((p+1)/2)^e` when `p == 1 mod 4`,
  - `v(p^e) = ((1-p)/2)^e` when `p == 3 mod 4`.

Conjecture (OEIS A272295, FORMULA section):
  `Sum_{n >= 1, n not divisible by 2 or 3} (moebius(n)/v(n))^2 = 7/5 = 1.4.`

Formalization notes:
* `vPrime p` gives the prime value of `v`: `0` at `p = 2`, `(p + 1) / 2` for `p ≡ 1 (mod 4)`,
  and `(1 - p) / 2` for `p ≡ 3 (mod 4)` (using integer division, which is exact for odd `p`).
* `v n` is the product of `vPrime p` over `n.primeFactorsList` (with `v 0 = 0`, `v 1 = 1`),
  which is completely multiplicative on `ℕ` and matches all 64 OEIS DATA terms of
  `a(n) = v(2*n + 1)` for `0 ≤ n ≤ 63`.
* The conjectured infinite sum over `{n ≥ 1 | ¬(2 ∣ n) ∧ ¬(3 ∣ n)}` is written as a `tsum`
  over `ℕ` of the nonnegative real term `((moebius n : ℝ) / (v n : ℝ)) ^ 2` on that domain.
-/

namespace OMA.S_oeis_a272295

/-- Prime value of the completely multiplicative function `v` of OEIS A272295. -/
def vPrime (p : ℕ) : ℤ :=
  if p = 2 then 0
  else if p % 4 = 1 then ((p : ℤ) + 1) / 2
  else (1 - (p : ℤ)) / 2

/-- The completely multiplicative sequence `v` of OEIS A272295, with `v 0 = 0` and `v 1 = 1`. -/
def v (n : ℕ) : ℤ :=
  if n = 0 then 0 else (n.primeFactorsList.map vPrime).prod

/-- OEIS A272295: `a(n) = v(2*n + 1)` (offset 0). -/
def a (n : ℕ) : ℤ :=
  v (2 * n + 1)

/-- Conjecture from OEIS A272295:
`∑_{n ≥ 1, ¬(2 ∣ n), ¬(3 ∣ n)} (μ(n) / v(n))^2 = 7/5`. -/
theorem main :
    (∑' n : ℕ, if 1 ≤ n ∧ ¬ (2 ∣ n) ∧ ¬ (3 ∣ n) then
      ((ArithmeticFunction.moebius n : ℝ) / (v n : ℝ)) ^ 2 else 0) = 7 / 5 := by
  sorry

end OMA.S_oeis_a272295
