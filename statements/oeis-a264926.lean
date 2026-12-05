import Mathlib

/-!
# A264926: Euler product and 6-color partitions with every color in each part

Source: https://oeis.org/A264926

`1, 0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 463, 798, 1329, 2184, 3696, 6552, 12405, 24486, …`
(offset `0`): `a(n)` is the coefficient of `x ^ n` in the formal power series
`1 / Product_{k ≥ 0} (1 - x ^ (k + 6)) ^ ((k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) / 5!)`.

Conjecture (OEIS A264926): `a(n)` is the number of partitions of `n` objects of `6` colors where
each part must contain at least one object of each color.

## Encoding

* `binomExp k` is `(k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) / Nat.factorial 5`.
* `denomProd N` is the finite product
  `∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (k + 6)) ^ binomExp k` in `PowerSeries ℤ`.
* `a n` is `PowerSeries.coeff n (Ring.inverse (denomProd (n + 1)))`, which equals the `x ^ n`
  coefficient of `1 / Product_{k ≥ 0} (1 - x ^ (k + 6)) ^ binomExp k` since all factors with
  `k ≥ n + 1` have degree `k + 6 > n`.
* `ColorTuple` is `Fin 6 → ℕ` (counts of the `6` colors in a single part), with `tupleSize c`
  equal to `∑ i : Fin 6, c i`.
* `SixColorPartition n` is the type of multisets `parts` of `ColorTuple`s where every part has
  `c i ≥ 1` for all `i : Fin 6` and the sum of `tupleSize` over `parts` equals `n`.
* `main` states `∀ n : ℕ, a n = (Nat.card (SixColorPartition n) : ℤ)`.
-/

namespace OMA.S_oeis_a264926

/-- Exponent `(k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) / 5!` in the Euler product. -/
def binomExp (k : ℕ) : ℕ :=
  (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) / Nat.factorial 5

/-- Truncated denominator product `∏_{k < N} (1 - X^(k + 6)) ^ binomExp k` in `PowerSeries ℤ`. -/
noncomputable def denomProd (N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (k + 6)) ^ binomExp k

/-- A264926 (offset `0`): coefficient of `X ^ n` in
`1 / Product_{k ≥ 0} (1 - X ^ (k + 6)) ^ binomExp k`. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n (Ring.inverse (denomProd (n + 1)))

/-- Color counts of a single part in a 6-color partition. -/
abbrev ColorTuple := Fin 6 → ℕ

/-- Total number of objects in a single 6-color part. -/
def tupleSize (c : ColorTuple) : ℕ :=
  ∑ i : Fin 6, c i

/-- A partition of `n` objects of 6 colors where each part contains at least one of each color. -/
structure SixColorPartition (n : ℕ) where
  parts : Multiset ColorTuple
  parts_pos : ∀ c ∈ parts, ∀ i : Fin 6, 1 ≤ c i
  parts_sum : (parts.map tupleSize).sum = n

theorem main : ∀ n : ℕ, a n = (Nat.card (SixColorPartition n) : ℤ) := by
  sorry

end OMA.S_oeis_a264926
