import Mathlib

/-!
# p-integrality of ζ(1 − k)/2 when p − 1 ∤ k (the case p ∤ k)

Source: https://arxiv.org/abs/2101.01879 (E. E. Eischen, An introduction to Eisenstein measures,
Section 3, Example 3.2)

> Let k ≥ 4 be an even integer. Consider the level 1, weight k Eisenstein series G_k whose Fourier
> expansion is given by G_k(z) = ζ(1−k)/2 + ∑_{n≥1} σ_{k−1}(n) q^n where q = e^{2πiz} and
> σ_{k−1}(n) = ∑_{d∣n} d^{k−1}. In the 1800s, Kummer proved that if p−1 ∤ k, then ζ(1−k)/2 is
> p-integral, as well as that if k ≡ k′ mod p−1, then ζ(1−k)/2 ≡ ζ(1−k′)/2 mod p.

What is stated: the first of Kummer's results quoted in the example (the p-integrality of the
constant term ζ(1−k)/2 of G_k), in the special case where the prime p does not divide k: for
every prime p and every even k ≥ 4 with p − 1 ∤ k and p ∤ k, the number ζ(1−k)/2 is a rational
number whose reduced denominator is not divisible by p. The case p ∣ k of Kummer's result (which
needs von Staudt's theorem on numerators of Bernoulli numbers) and the congruence
ζ(1−k)/2 ≡ ζ(1−k′)/2 mod p are not stated here.

Conventions: ζ is Mathlib's `riemannZeta` (a function ℂ → ℂ), evaluated at the integer 1 − k.
A rational number is p-integral when p does not divide its reduced denominator `Rat.den`; the
statement says that ζ(1−k)/2 equals (the image in ℂ of) such a rational number.
-/

namespace OMA.S_arxiv_2101_01879

theorem main : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 4 ≤ k → Even k → ¬ (p - 1 ∣ k) → ¬ p ∣ k →
    ∃ r : ℚ, ¬ p ∣ r.den ∧ riemannZeta (1 - k) / 2 = r := by
  sorry

end OMA.S_arxiv_2101_01879
