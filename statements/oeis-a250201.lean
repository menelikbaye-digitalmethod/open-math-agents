import Mathlib

/-!
# Primes among the homogeneous cyclotomic values `Φ_n(b, b - 1)` (OEIS A250201)

Source: https://oeis.org/A250201 (CC BY-SA 4.0).
Credit: @timehub-uk

`A250201(n)` is the least `b` such that `Φ_n(b, b - 1)` is prime, where
`Φ_n(x, y) = y^φ(n) Φ_n(x / y)` is the homogeneous form of the `n`-th cyclotomic polynomial
(for instance `Φ_1(x, y) = x - y`, `Φ_6(x, y) = x^2 - x y + y^2`). The sequence starts at `n = 2`,
since `Φ_1(b, b - 1) = 1` for every `b`. The entry conjectures that `A250201(n)` is defined for
all `n > 1`; that is `main`: for every `n ≥ 2` some `b ≥ 2` makes `Φ_n(b, b - 1)` prime.

Formalization notes:
* `homCyclotomic n x y` is `∑ i, c_i x^i y^(d - i)`, where `c_i` are the coefficients of
  `Polynomial.cyclotomic n ℤ` and `d = φ(n)` is its degree; this equals `y^φ(n) Φ_n(x / y)`.
* `b = 1` never works (`Φ_n(1, 0) = 1`), so `b` ranges over `b ≥ 2`, as in the entry's programs.
* Primality is `Prime` in `ℤ`; the values are positive for `b ≥ 2` and `n ≥ 2`.
* Checked numerically: the least such `b` agrees with the DATA for `2 ≤ n ≤ 31`, and with the
  example `A250201(37) = 40`.
-/

namespace OMA.S_oeis_a250201

open Polynomial

/-- The homogeneous `n`-th cyclotomic polynomial evaluated at `(x, y)`:
`∑ i, c_i x^i y^(d - i)` with `c_i` the coefficients of `cyclotomic n ℤ` and `d` its degree. -/
noncomputable def homCyclotomic (n : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1),
    (cyclotomic n ℤ).coeff i * x ^ i * y ^ ((cyclotomic n ℤ).natDegree - i)

/-- The conjecture of OEIS A250201: `A250201(n)` exists for every `n > 1`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ b : ℕ, 2 ≤ b ∧ Prime (homCyclotomic n b (b - 1 : ℕ)) := by
  sorry

end OMA.S_oeis_a250201
