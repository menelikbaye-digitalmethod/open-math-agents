import Mathlib

/-!
# OEIS A290740: a(n) = A290735(n) - |A290737(n) + A290739(n)|

Source: https://oeis.org/A290740
Credit: Sudharsan Rajendiran

A290740(n) (offset 0) is `A290735(n) - |A290737(n) + A290739(n)|`. George E. Andrews (The
Bhargava-Adiga Summation and Partitions, 2016) conjectures that `a(n) ≥ 1` for all `n`.
The weighted partition counts A290735 and A290737 are given in the entries (Maple code, from
Andrews' paper) by q-series generating functions, which we use as definitions:
* A290735(n) is the coefficient of `q^n` in
  `Sum_{m ≥ 0} (-1)^m q^(m(m+1)) / ((q; q^2)_(m+1) (1 - q^(2m+1)))`;
* A290737(n) is the coefficient of `q^(2n+1)` in `Sum_{m ≥ 0} q^(2m+1) (q^2; q^4)_m / (1 - q^(4m+2))`;
* A290739(n) is `(-1)^(j+1)` if `n = 3j^2 + 2j` or `n = 3j^2 + 4j + 1` for some `j ≥ 0`, else `0`.
Here `(a; q)_k = (1 - a)(1 - aq)...(1 - aq^(k-1))`.

Conventions: power series over `ℚ`; the `m`-th summand of the first series has order at least
`m(m+1) ≥ m` and that of the second at least `2m+1`, so the coefficient of `q^N` of each infinite
sum equals that of its partial sum over `m ≤ N`, which is what we take. The values are integers;
we state `1 ≤ a n` in `ℚ`. In A290739 at most one `j` matches (the numbers `3j^2 + 2j` and
`3j^2 + 4j + 1` are all distinct), and any match has `j ≤ n`, so a sum over `j ≤ n` is used.
-/

namespace OMA.S_oeis_a290740

open PowerSeries

/-- The `m`-th summand of the A290735 generating function. -/
noncomputable def t1 (m : ℕ) : PowerSeries ℚ :=
  (-1) ^ m * X ^ (m * (m + 1)) *
    ((∏ j ∈ Finset.range (m + 1), (1 - X ^ (2 * j + 1))) * (1 - X ^ (2 * m + 1)))⁻¹

/-- The `m`-th summand of the series whose odd bisection gives A290737. -/
noncomputable def t2 (m : ℕ) : PowerSeries ℚ :=
  X ^ (2 * m + 1) * (∏ j ∈ Finset.range m, (1 - X ^ (4 * j + 2))) * (1 - X ^ (4 * m + 2))⁻¹

/-- A290735(n). -/
noncomputable def A290735 (n : ℕ) : ℚ := coeff n (∑ m ∈ Finset.range (n + 1), t1 m)

/-- A290737(n): the coefficient of `q^(2n+1)`. -/
noncomputable def A290737 (n : ℕ) : ℚ := coeff (2 * n + 1) (∑ m ∈ Finset.range (2 * n + 2), t2 m)

/-- A290739(n). -/
noncomputable def A290739 (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    if n = 3 * j ^ 2 + 2 * j ∨ n = 3 * j ^ 2 + 4 * j + 1 then (-1) ^ (j + 1) else 0

/-- A290740(n) = A290735(n) - |A290737(n) + A290739(n)|. -/
noncomputable def a (n : ℕ) : ℚ := A290735 n - |A290737 n + A290739 n|

theorem main : ∀ n : ℕ, 1 ≤ a n := by
  sorry

end OMA.S_oeis_a290740
