import Mathlib

/-!
# Estimating a sum of gauss sums

Source: https://mathoverflow.net/questions/76030
Credit: @bry789123-star

On the way to its question the post bounds a character sum trivially by the
quantity `(p-1) * sum_{a=1}^{p-1} (p-1)/ord_p(a)` and states the exact evaluation
`(p-1) * sum_{a=1}^{p-1} (p-1)/ord_p(a) = (p-1)^2 * sum_{d | p-1} phi(d)/d`
for a prime `p`, where `ord_p(a)` is the multiplicative order of `a` modulo `p`
and `phi` is Euler's totient function.  That identity is stated here.  The
post's wider question (whether the full sum over primes is `o(x)`) is not what
is stated.
-/

namespace OMA.S_mo_76030

theorem main : ∀ p : ℕ, p.Prime →
    ((p : ℚ) - 1) * ∑ a ∈ Finset.Icc 1 (p - 1),
        ((p : ℚ) - 1) / (orderOf ((a : ℕ) : ZMod p) : ℚ)
      = ((p : ℚ) - 1) ^ 2 * ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) / (d : ℚ) := by
  sorry

end OMA.S_mo_76030
