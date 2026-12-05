import Mathlib

/-!
# A229616: Expansion of (phi(-q)^3 / phi(-q^3))^2 in powers of q

Source: https://oeis.org/A229616
Credit: @marcusbuffett

Conjecture (Thomas Baruchel, Jun 23 2018), recorded in A229616:
  -3 A122858(n) - A229616(n) + 4 A282031(n) = 0 for all n.

The definitions below follow the companion entry https://oeis.org/A282031, where the same
conjecture is recorded.

Conjecture by Thomas Baruchel, June 23, 2018:
  -3 * A122858(n) - A229616(n) + 4 * A282031(n) = 0
for every nonnegative integer n.

References:
* https://oeis.org/A282031
* https://oeis.org/A122858
* https://oeis.org/A229616

Each sequence is defined independently using its
documented divisor-sum formula.
-/

namespace OMA.S_oeis_a229616

open scoped BigOperators

/-- OEIS A282031. -/
def A282031 (n : ℕ) : ℤ :=
  if n = 0 then 1
  else
    3 * ∑ d ∈ n.divisors,
      (if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ)

/-- OEIS A122858. -/
def A122858 (n : ℕ) : ℤ :=
  if n = 0 then 1
  else
    -8 * ∑ d ∈ n.divisors,
      (-1 : ℤ) ^ d * (d : ℤ)

/-- Periodic coefficients in the divisor-sum formula
    for OEIS A229616. -/
def weight229616 (d : ℕ) : ℤ :=
  match d % 6 with
  | 0 => 0
  | 1 => 1
  | 2 => -3
  | 3 => 4
  | 4 => -3
  | _ => 1

/-- OEIS A229616. -/
def A229616 (n : ℕ) : ℤ :=
  if n = 0 then 1
  else
    -12 * ∑ d ∈ n.divisors,
      weight229616 d * (d : ℤ)

/-- Thomas Baruchel's conjectured identity. -/
theorem main :
    ∀ n : ℕ,
      -3 * A122858 n - A229616 n + 4 * A282031 n = 0 := by
  sorry

end OMA.S_oeis_a229616
