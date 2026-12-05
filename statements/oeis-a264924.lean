import Mathlib

/-!
# A264924: Euler product and 4-color partitions with every color in each part

Source: https://oeis.org/A264924

`1, 0, 0, 0, 1, 4, 10, 20, 36, 60, 104, 180, 336, 620, 1174, 2160, 3961, 7100, 12690, 22424, …`
(offset `0`): `a(n)` is the coefficient of `x ^ n` in the formal power series
`1 / Product_{k ≥ 0} (1 - x ^ (k + 4)) ^ ((k + 1) * (k + 2) * (k + 3) / 3!)`.

Conjecture (OEIS A264924): `a(n)` is the number of partitions of `n` objects of `4` colors where
each part must contain at least one object of each color.

## Encoding

* `binomExp k` is `(k + 1) * (k + 2) * (k + 3) / Nat.factorial 3`.
* `denomProd N` is the finite product
  `∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (k + 4)) ^ binomExp k` in `PowerSeries ℤ`.
* `a n` is `PowerSeries.coeff n (Ring.inverse (denomProd (n + 1)))`, which equals the `x ^ n`
  coefficient of `1 / Product_{k ≥ 0} (1 - x ^ (k + 4)) ^ binomExp k` since all factors with
  `k ≥ n + 1` have degree `k + 4 > n`.
* `ColorTuple` is `Fin 4 → ℕ` (counts of the `4` colors in a single part), with `tupleSize c`
  equal to `∑ i : Fin 4, c i`.
* `FourColorPartition n` is the type of multisets `parts` of `ColorTuple`s where every part has
  `c i ≥ 1` for all `i : Fin 4` and the sum of `tupleSize` over `parts` equals `n`.
* `main` states `∀ n : ℕ, a n = (Nat.card (FourColorPartition n) : ℤ)`.
-/

namespace OMA.S_oeis_a264924

/-- Exponent `(k + 1) * (k + 2) * (k + 3) / 3!` in the Euler product. -/
def binomExp (k : ℕ) : ℕ :=
  (k + 1) * (k + 2) * (k + 3) / Nat.factorial 3

/-- Truncated denominator product `∏_{k < N} (1 - X^(k + 4)) ^ binomExp k` in `PowerSeries ℤ`. -/
noncomputable def denomProd (N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (k + 4)) ^ binomExp k

/-- A264924 (offset `0`): coefficient of `X ^ n` in
`1 / Product_{k ≥ 0} (1 - X ^ (k + 4)) ^ binomExp k`. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n (Ring.inverse (denomProd (n + 1)))

/-- Color counts of a single part in a 4-color partition. -/
abbrev ColorTuple := Fin 4 → ℕ

/-- Total number of objects in a single 4-color part. -/
def tupleSize (c : ColorTuple) : ℕ :=
  ∑ i : Fin 4, c i

/-- A partition of `n` objects of 4 colors where each part contains at least one of each color. -/
structure FourColorPartition (n : ℕ) where
  parts : Multiset ColorTuple
  parts_pos : ∀ c ∈ parts, ∀ i : Fin 4, 1 ≤ c i
  parts_sum : (parts.map tupleSize).sum = n

theorem main : ∀ n : ℕ, a n = (Nat.card (FourColorPartition n) : ℤ) := by
  sorry

end OMA.S_oeis_a264924
