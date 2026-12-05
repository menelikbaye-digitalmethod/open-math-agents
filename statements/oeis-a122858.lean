import Mathlib

/-!
# A122858: Expansion of E(k) * K(k) * (2/Pi)^2 in powers of q^2 where E(), K() are complete elliptic integrals and the nome q = exp( -Pi * K(k') / K(k)).

Source: https://oeis.org/A122858
Credit: @kristianstoyl

The conjecture listed in the entry (formula section, Thomas Baruchel, Jun 23 2018):
* Conjecture: -3 A122858(n) - A229616(n) + 4 A282031(n) = 0 for all n.

The same conjecture line also appears in the entries A229616 and A282031.

Conventions (interpretation choices):
- All three sequences have offset 0 and the identity is stated for every natural number n
  (n = 0 included, where the three values are 1, 1, 1).
- The three sequences are defined by the explicit (non-conjectural) divisor-sum formulas given in
  their entries, not by the elliptic-integral / theta-function / Eisenstein-series names:
  * A122858: the PARI program in the entry, `a(n) = if(n<1, n==0, -8 * sumdiv(n, d, (-1)^d * d))`
    (equivalently the listed formula a(n) = 8 * A002129(n) for n > 0).
  * A229616: the PARI program in the entry,
    `a(n) = if(n<1, n==0, -12 * sumdiv(n, d, d * [0, 1, -3, 4, -3, 1][d%6 + 1]))`.
  * A282031: the formula in the entry, a(n) = 3 * Sum_{d | n} A061347(d) * d for n >= 1 and
    a(0) = 1, where A061347 is the period 3 sequence 1, 1, -2, 1, 1, -2, ... (offset 1), that is,
    A061347(d) = -2 if 3 divides d and 1 otherwise.
- Everything is computed in the integers; no natural subtraction occurs.

Data check: evaluated in Lean, `a` reproduces all 50 DATA terms of A122858 (n = 0..49),
`A229616` reproduces all 45 DATA terms of A229616 (n = 0..44), and `A282031` reproduces all
60 DATA terms of A282031 (n = 0..59).
-/

namespace OMA.S_oeis_a122858

/-- OEIS A122858 (offset 0): `a(0) = 1` and `a(n) = -8 * Sum_{d | n} (-1)^d * d` for `n ≥ 1`. -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 1 else -8 * ∑ d ∈ n.divisors, (-1 : ℤ) ^ d * (d : ℤ)

/-- The period 6 weights `[0, 1, -3, 4, -3, 1]`, indexed by `d mod 6`, of the divisor sum for
A229616. -/
def weight229616 (d : ℕ) : ℤ :=
  match d % 6 with
  | 0 => 0
  | 1 => 1
  | 2 => -3
  | 3 => 4
  | 4 => -3
  | _ => 1

/-- OEIS A229616 (offset 0): value `1` at `0` and
`-12 * Sum_{d | n} d * [0, 1, -3, 4, -3, 1][d mod 6]` for `n ≥ 1`. -/
def A229616 (n : ℕ) : ℤ :=
  if n = 0 then 1 else -12 * ∑ d ∈ n.divisors, weight229616 d * (d : ℤ)

/-- OEIS A282031 (offset 0): value `1` at `0` and `3 * Sum_{d | n} A061347(d) * d` for `n ≥ 1`,
where `A061347(d)` is `-2` if `3 ∣ d` and `1` otherwise. -/
def A282031 (n : ℕ) : ℤ :=
  if n = 0 then 1 else 3 * ∑ d ∈ n.divisors, (if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ)

/-- Conjecture (Thomas Baruchel): `-3 A122858(n) - A229616(n) + 4 A282031(n) = 0` for all `n`. -/
theorem main : ∀ n : ℕ, -3 * a n - A229616 n + 4 * A282031 n = 0 := by
  sorry

end OMA.S_oeis_a122858
