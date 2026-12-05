import OMAReductions.R_oeis_a246914_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a246914.R1.H2.R1.H2`: `σ(2p+1) ≠ pk + 3` for `k ≥ 5`, `k ≡ 3 (mod 4)`, split by `ω(2p+1)`

Context: OEIS A246914 (primes `p` with `σ(2p+1) = 3(p+1)`) and Krizek's conjecture that these are
the primes with `σ(2p+1) mod p = 3`. This step excludes `σ(2p+1) = pk + 3` for `k ≥ 5`,
`k ≡ 3 (mod 4)`. We split on `ω(2p+1) = (2p+1).primeFactors.card`.

* `H1`: at most four distinct prime factors. Here the equation is impossible by an abundancy
  bound. With `N = 2p + 1` and `k ≥ 5`, `2σ(N) = 2pk + 6 ≥ 10p + 6 = 5N + 1`, so `σ(N)/N > 5/2`.
  But `σ(N)/N < ∏_{q ∣ N} q/(q - 1)`, and for at most four distinct odd primes this product is at
  most `(3/2)(5/4)(7/6)(9/8) = 945/384 < 5/2` (the `i`-th smallest odd prime factor is at least
  `2i + 1`).
* `H2`: at least five distinct prime factors (the open remainder). The abundancy bound no longer
  applies, since `(3/2)(5/4)(7/6)(11/10)(13/12) > 5/2`.
-/
-- Credit: @givanse

namespace OMA.R_oeis_a246914_R1_H2_R1_H2_R1

/-- At most four distinct prime factors of `2p + 1`. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → k % 4 = 3 → (2 * p + 1).primeFactors.card ≤ 4 →
    ArithmeticFunction.sigma 1 (2 * p + 1) ≠ p * k + 3

/-- At least five distinct prime factors of `2p + 1` (the open remainder). -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → k % 4 = 3 → 5 ≤ (2 * p + 1).primeFactors.card →
    ArithmeticFunction.sigma 1 (2 * p + 1) ≠ p * k + 3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1.H2 := by
  intro h1 h2 p k hp hk hk4
  rcases le_or_gt (2 * p + 1).primeFactors.card 4 with hc | hc
  · exact h1 p k hp hk hk4 hc
  · exact h2 p k hp hk hk4 hc

end OMA.R_oeis_a246914_R1_H2_R1_H2_R1
