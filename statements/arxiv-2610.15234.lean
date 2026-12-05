import Mathlib

/-!
# Binomial coefficients over the prime-local rationals

Moris Metin Bardavid and Ruth Lawrence, *Quantum Pick’s Theorem in two dimensions*,
Lemma 2.1.
https://arxiv.org/abs/2610.15234

For a prime p, a rational number lies in the localization of the integers at p
exactly when its reduced denominator is not divisible by p. Taking a
generalized binomial coefficient of any nonnegative integer order preserves
membership in this localization.
-/

namespace OMA.S_arxiv_2610_15234

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a : ℚ) (n : ℕ),
    ¬ p ∣ a.den → ¬ p ∣ (Ring.choose a n).den := by
  sorry

end OMA.S_arxiv_2610_15234
