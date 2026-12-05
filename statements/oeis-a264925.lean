import Mathlib

/-!
# A264925: Euler product and 5-color partitions with every color in each part

Source: https://oeis.org/A264925

`1, 0, 0, 0, 0, 1, 5, 15, 35, 70, 127, 215, 360, 605, 1080, 2003, 3890, 7570, 14715, 27960, …`
(offset `0`): `a(n)` is the coefficient of `x ^ n` in the formal power series
`1 / Product_{k ≥ 0} (1 - x ^ (k + 5)) ^ ((k + 1) * (k + 2) * (k + 3) * (k + 4) / 4!)`.

Conjecture (OEIS A264925): `a(n)` is the number of partitions of `n` objects of `5` colors where
each part must contain at least one object of each color.

## Encoding

* `binomExp k` is `(k + 1) * (k + 2) * (k + 3) * (k + 4) / Nat.factorial 4`.
* `denomProd N` is the finite product
  `∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (k + 5)) ^ binomExp k` in `PowerSeries ℤ`.
* `a n` is `PowerSeries.coeff n (Ring.inverse (denomProd (n + 1)))`, which equals the `x ^ n`
  coefficient of `1 / Product_{k ≥ 0} (1 - x ^ (k + 5)) ^ binomExp k` since all factors with
  `k ≥ n + 1` have degree `k + 5 > n`.
* `ColorTuple` is `Fin 5 → ℕ` (counts of the `5` colors in a single part), with `tupleSize c`
  equal to `∑ i : Fin 5, c i`.
* `FiveColorPartition n` is the type of multisets `parts` of `ColorTuple`s where every part has
  `c i ≥ 1` for all `i : Fin 5` and the sum of `tupleSize` over `parts` equals `n`.
* `main` states `∀ n : ℕ, a n = (Nat.card (FiveColorPartition n) : ℤ)`.
-/

namespace OMA.S_oeis_a264925

/-- Exponent `(k + 1) * (k + 2) * (k + 3) * (k + 4) / 4!` in the Euler product. -/
def binomExp (k : ℕ) : ℕ :=
  (k + 1) * (k + 2) * (k + 3) * (k + 4) / Nat.factorial 4

/-- Truncated denominator product `∏_{k < N} (1 - X^(k + 5)) ^ binomExp k` in `PowerSeries ℤ`. -/
noncomputable def denomProd (N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (k + 5)) ^ binomExp k

/-- A264925 (offset `0`): coefficient of `X ^ n` in
`1 / Product_{k ≥ 0} (1 - X ^ (k + 5)) ^ binomExp k`. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n (Ring.inverse (denomProd (n + 1)))

/-- Color counts of a single part in a 5-color partition. -/
abbrev ColorTuple := Fin 5 → ℕ

/-- Total number of objects in a single 5-color part. -/
def tupleSize (c : ColorTuple) : ℕ :=
  ∑ i : Fin 5, c i

/-- A partition of `n` objects of 5 colors where each part contains at least one of each color. -/
structure FiveColorPartition (n : ℕ) where
  parts : Multiset ColorTuple
  parts_pos : ∀ c ∈ parts, ∀ i : Fin 5, 1 ≤ c i
  parts_sum : (parts.map tupleSize).sum = n

theorem main : ∀ n : ℕ, a n = (Nat.card (FiveColorPartition n) : ℤ) := by
  sorry

end OMA.S_oeis_a264925
