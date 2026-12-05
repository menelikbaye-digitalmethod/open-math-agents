import Mathlib

/-!
# A conjectural series for 1/pi with generalized central trinomial coefficients (Zhi-Wei Sun)

Source: https://arxiv.org/abs/2009.04379
(Zhi-Wei Sun, Some new series for 1/pi motivated by congruences)
Credit: @faddat

From the abstract: we conjecture that

  sum_{k >= 0} (4290 k + 367) / 3136^k * binom(2k, k) * T_k(14, 1) * T_k(17, 16) = 5390 / pi,

where T_k(b, c) is the coefficient of x^k in the expansion of (x^2 + b x + c)^k.

The generalized central trinomial coefficient is defined below literally as that
polynomial coefficient, over the integers.
-/

namespace OMA.S_arxiv_2009_04379

open Polynomial in
/-- `T k b c` is the coefficient of `x ^ k` in `(x ^ 2 + b x + c) ^ k`. -/
noncomputable def T (k : ℕ) (b c : ℤ) : ℤ :=
  ((X ^ 2 + C b * X + C c : ℤ[X]) ^ k).coeff k

/-- Conjecture: the series converges to `5390 / π`. -/
theorem main :
    HasSum
      (fun k : ℕ =>
        (4290 * (k : ℝ) + 367) / (3136 : ℝ) ^ k *
          ((Nat.choose (2 * k) k : ℝ) * (T k 14 1 : ℝ) * (T k 17 16 : ℝ)))
      (5390 / Real.pi) := by
  sorry

end OMA.S_arxiv_2009_04379
