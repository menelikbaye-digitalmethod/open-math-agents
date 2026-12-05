import Mathlib

/-!
# Eichler-Shimura special case (Silverman-Tate exercise 4.6): `M_p + N_p = p` for small primes

The question asks why `M_p + N_p = p`, where `M_p` is the number of solutions of
`y^2 = x^3 - 4 x^2 + 16` in `F_p x F_p` and `N_p` is the coefficient of `q^p` in
`F(q) = q * prod_{n >= 1} (1 - q^n)^2 (1 - q^(11 n))^2`.

This file formalizes the finite special case: the identity for every odd prime `p <= 31`
(including `p = 11`; the naive count fails at `p = 2`, where this model is not minimal).
It is not the full theorem for all primes.

Source: https://mathoverflow.net/questions/456507
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* `M p` counts affine solutions in `ZMod p x ZMod p` (no point at infinity), which is the
  convention in which the identity reads `M_p + N_p = p`.
* The coefficient of `q^n` in the infinite product only involves the factors `k <= n`, so
  `N n` takes the coefficient of `q^n` in `q * prod_{k=1}^{n} (1 - q^k)^2 (1 - q^(11k))^2`
  (an exact reading, since the omitted factors are `1` modulo `q^(n+1)`).
* Controls (computed): `N 3 = -1`, `N 5 = 1`, `N 7 = -2`, `N 11 = 1`.
-/

namespace OMA.S_mo_456507

open PowerSeries Finset

/-- Number of solutions of `y^2 = x^3 - 4 x^2 + 16` in `F_p x F_p`. -/
noncomputable def M (p : ℕ) : ℕ :=
  Nat.card {z : ZMod p × ZMod p // z.2 ^ 2 = z.1 ^ 3 - 4 * z.1 ^ 2 + 16}

/-- Coefficient of `q^n` in `q * prod_{k=1}^n (1 - q^k)^2 (1 - q^(11 k))^2`. -/
noncomputable def N (n : ℕ) : ℤ :=
  coeff n ((X : PowerSeries ℤ) * ∏ k ∈ Icc 1 n, ((1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2))

/-- The identity `M_p + N_p = p` for all odd primes `p <= 31`. -/
theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 31 → (M p : ℤ) + N p = p := by
  sorry

end OMA.S_mo_456507
