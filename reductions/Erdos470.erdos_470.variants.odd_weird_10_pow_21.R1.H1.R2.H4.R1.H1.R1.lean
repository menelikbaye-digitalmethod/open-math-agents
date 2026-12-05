import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1
-- Credit: @joe-salamy

/-!
The card-ten multiples of three, split by the exponent of the smallest prime.

In this leaf three divides `n` and `n` has exactly ten distinct prime factors, so
`3 ^ n.factorization 3` is the contribution of the smallest prime to the product.
Pinning that exponent is what made the merged card-thirteen kills (which pin the
exponent of five) available, and it removes the infinite family of exponents from
each branch: the first branch is the squarefree-in-three class, the second has five
squared, and the third has three at least cubed, which costs `27` in the product.

Every branch is inhabited, so none of them can be closed by a vacuity argument.
Below `10 ^ 21` the three numbers
`3 * 5 * 7 * 37 * 59 * 79 * 83 * 89 * 97 * 101`,
`3 ^ 2 * 5 * 17 * 41 * 67 * 73 * 83 * 89 * 97 * 101` and
`3 ^ 3 * 5 * 23 * 67 * 71 * 79 * 83 * 89 * 97 * 101`
are odd, have ten prime factors, are divisible by three, are abundant
(abundancy index about 2.019) and have every proper divisor deficient: the index
of each `n / p` is the index of `n` times `p * (p ^ e - 1) / (p ^ (e + 1) - 1)`,
which stays below two for all ten primes.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 = 1 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 = 2 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ≠ 1 → n.factorization 3 ≠ 2 →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H1 := by
  intro h1 h2 h3 n hn ho ha hp hd hcard
  by_cases e1 : n.factorization 3 = 1
  · exact h1 n hn ho ha hp hd hcard e1
  by_cases e2 : n.factorization 3 = 2
  · exact h2 n hn ho ha hp hd hcard e2
  · exact h3 n hn ho ha hp hd hcard e1 e2

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1
