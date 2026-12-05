import Mathlib

/-!
# OEIS A174341: numerator of Bernoulli(n, 1) + 1/(n+1)

Source: https://oeis.org/A174341
Credit: Sudharsan Rajendiran

A174341: `a(n)` is the numerator of `Bernoulli(n, 1) + 1/(n+1)` (offset 0), i.e. of
`A164555(n)/A027642(n) + 1/(n+1)`, where `A164555(n)/A027642(n)` is the Bernoulli number with
`B(1) = +1/2`. Thomas Ordowski conjectures (Jul 2019): the numerator of
`A164555(n)/(n+1) + A027642(n)/(n+1)^2` is `a(n)`, and the denominator of this fraction is equal
to 1 if and only if `n+1` is prime or 1. (The if part is known.) We state both claims as a
conjunction for every `n`.

Conventions: `Bernoulli(n, 1)` is Mathlib's `bernoulli' n` (the Bernoulli numbers with
`B(1) = +1/2`); `A164555(n)` and `A027642(n)` are its reduced numerator `(bernoulli' n).num` and
denominator `(bernoulli' n).den`. Numerators and denominators of rationals are those of the
reduced form (`Rat.num`, `Rat.den`).
-/

namespace OMA.S_oeis_a174341

/-- A174341(n): the numerator of `Bernoulli(n, 1) + 1/(n+1)`. -/
noncomputable def a (n : ℕ) : ℤ := (bernoulli' n + 1 / ((n : ℚ) + 1)).num

/-- The fraction `A164555(n)/(n+1) + A027642(n)/(n+1)^2`. -/
noncomputable def q (n : ℕ) : ℚ :=
  ((bernoulli' n).num : ℚ) / ((n : ℚ) + 1) + ((bernoulli' n).den : ℚ) / ((n : ℚ) + 1) ^ 2

theorem main : ∀ n : ℕ, (q n).num = a n ∧ ((q n).den = 1 ↔ ((n + 1).Prime ∨ n + 1 = 1)) := by
  sorry

end OMA.S_oeis_a174341
