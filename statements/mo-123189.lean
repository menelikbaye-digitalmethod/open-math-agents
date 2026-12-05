import Mathlib

/-!
# Inequality for square of the subgaussian distributions

Source: https://mathoverflow.net/questions/123189

Formalisation notes.
* a is a unit vector in ℝ^n (the sum of the squares of its coordinates is 1),
  w_1, ..., w_n are independent Rademacher signs and v is the sum of the a_i w_i.
  The expectation of a function of v is written as the average over the 2^n sign
  vectors ε : Fin n → Bool, where ε i = true stands for w_i = 1 and ε i = false
  for w_i = -1.
* z is a standard normal random variable; its expectation is the integral against
  the standard Gaussian law `ProbabilityTheory.gaussianReal 0 1`. The independence
  of z from the w_i plays no role, as each side involves only one of them.
* The question takes as known that E exp(t v^2) is at most E exp(t z^2) for
  0 < t < 1/2, and asks whether the inequality also holds with the sign of t
  changed, for every t > 0. We formalise this question as the universal claim:
  for every n, every unit vector a and every t > 0,
  E exp(-t v^2) is at most E exp(-t z^2).
-/

namespace OMA.S_mo_123189

theorem main : ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → ∀ t : ℝ, 0 < t →
    (∑ ε : Fin n → Bool, Real.exp (-t * (∑ i, a i * (if ε i then 1 else -1)) ^ 2)) / 2 ^ n ≤
      ∫ z, Real.exp (-t * z ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) := by
  sorry

end OMA.S_mo_123189
