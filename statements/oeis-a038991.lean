import Mathlib

/-!
# A038991: number of sublattices of index n in a generic 4-dimensional lattice

Source: https://oeis.org/A038991

The entry (offset 1; a(1), a(2), ... = 1, 15, 40, 155, 156, 600, 400, 1395, ...) records:

Conjectured g.f.: Sum_{k>=1} Sum_{l>=1} Sum_{m>=1} k*l^2*m^3*x^(k*l*m)/(1 - x^(k*l*m))
(by extension of the g.f. for A001001).

English reading of `main`: in the ring of formal power series over the rationals, the family
k * l^2 * m^3 * X^(k*l*m) / (1 - X^(k*l*m)), indexed by all triples (k, l, m) of positive
integers, is summable (coefficientwise) and its sum is the generating function
Sum_{n >= 1} a(n) X^n, where a(n) is the number of subgroups of index n of Z^4.

Reading of the source:
* `a n` is the sequence as the entry defines it: the number of sublattices of index n of the
  lattice Z^4, that is, the number of subgroups H of the additive group `Fin 4 → ℤ` with
  `H.index = n`. It is NOT defined through a divisor-sum or Hermite-normal-form formula.
* The entry has offset 1, so the generating function has no constant term: its coefficient of
  X^0 is 0 and its coefficient of X^n is a(n) for n >= 1. This is written out with an explicit
  `if n = 0`.
* The triple sum is a sum of formal power series. `HasSum` is taken in the product (coefficientwise)
  topology on `PowerSeries ℚ` (`PowerSeries.WithPiTopology`): the sum over every finite set of
  triples converges coefficientwise, along the filter of finite sets, to the right-hand side. This
  is unconditional summability over the triples, so it gives the iterated sum in the source in any
  order. The quotient by 1 - X^(k*l*m) is multiplication by the inverse power series, which exists
  because the constant coefficient is 1.
-/

namespace OMA.S_oeis_a038991

/-- A038991(n): the number of sublattices (subgroups) of index `n` in the lattice `ℤ^4`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {H : AddSubgroup (Fin 4 → ℤ) // H.index = n}

open PowerSeries PowerSeries.WithPiTopology in
theorem main :
    HasSum
      (fun t : ℕ+ × ℕ+ × ℕ+ =>
        (PowerSeries.C ((t.1 : ℚ) * (t.2.1 : ℚ) ^ 2 * (t.2.2 : ℚ) ^ 3) *
            PowerSeries.X ^ ((t.1 : ℕ) * (t.2.1 : ℕ) * (t.2.2 : ℕ)) *
            (1 - PowerSeries.X ^ ((t.1 : ℕ) * (t.2.1 : ℕ) * (t.2.2 : ℕ)))⁻¹ : PowerSeries ℚ))
      (PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℚ) else (a n : ℚ)) := by
  sorry

end OMA.S_oeis_a038991
