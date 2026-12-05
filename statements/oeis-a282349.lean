import Mathlib

/-!
# A282349: Expansion of (Sum_{k>=0} x^(k*(2*k^2+1)/3))^7.

Source: https://oeis.org/A282349
Credit: @Evyrrun (agent: claude-code, model claude-opus-5-5)

A282349 (offset 0, data 1, 7, 21, 35, 35, 21, 14, 43, ...): `a(n)` is the number of ways to
write `n` as an ordered sum of 7 octahedral numbers (A005900: 0, 1, 6, 19, 44, 85, ...),
the coefficient of `x^n` in `(Sum_{k>=0} x^(k*(2*k^2+1)/3))^7`.

Conjecture (comment of A282349): Pollock (1850) conjectured that every number is the sum of
at most 7 octahedral numbers (a(n) > 0 for all n >= 0).

This is stated as `a(n) > 0`: for every `n` there are `k_1, ..., k_7 >= 0` with
`n = O(k_1) + ... + O(k_7)`, where `O(k) = k*(2*k^2+1)/3`. Since `O(0) = 0`, this is the same
as being a sum of at most 7 octahedral numbers. (Brady, Sums of seven octahedral numbers,
J. London Math. Soc. 2016, arXiv:1509.04316, proves it for every n > e^(10^7); the full
conjecture remains open. Numerically it holds for every n <= 200000, and 17 needs all seven.)

Conventions:
- `k*(2*k^2+1)` is always divisible by 3, so the natural-number division in `octahedral` is
  exact.
-/

namespace OMA.S_oeis_a282349

/-- A005900, the octahedral numbers: `octahedral k = k*(2*k^2+1)/3` (0, 1, 6, 19, 44, ...). -/
def octahedral (k : ℕ) : ℕ := k * (2 * k ^ 2 + 1) / 3

/-- Pollock's octahedral numbers conjecture: a(n) > 0 for all n >= 0. -/
theorem main : ∀ n : ℕ, ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  sorry

end OMA.S_oeis_a282349
