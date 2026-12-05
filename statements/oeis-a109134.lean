import Mathlib

/-!
# OEIS A109134: Kimberling's ratio-limit conjectures for floor-coefficient series

Source: https://oeis.org/A109134
Credit: Sudharsan Rajendiran

A109134 is the decimal expansion of `Phi = 1.7548776662...`, the real root of `1/x = (x-1)^2`.
Clark Kimberling (Jul 11 2017): suppose that `r` is a real number in `[3/2, 5/3)`, and let
`C(r) = (c(k))` be the coefficients of the Maclaurin series of
`1/(Sum_{k>=0} floor((k+1)*r) (-x)^k)`. Conjectures: the limit `L(r)` of `c(k+1)/c(k)` as
`k -> oo` exists, `L(r)` is discontinuous at `5/3`, and the left limit of `L(r)` as `r -> 5/3` is
`Phi`. We state the first and third conjectures as a conjunction: for every `r ∈ [3/2, 5/3)` the
ratios converge, and any function `L` giving these limits tends to `Phi` as `r -> 5/3` from the left.

Conventions: the series is taken over `ℝ` and inverted in `PowerSeries ℝ` (its constant term is
`floor r = 1`). `Phi` is characterized as a real `φ > 0` with `1/φ = (φ-1)^2` (there is only one
real root). The discontinuity at `5/3` is not stated: at `r = 5/3` the ratios do not converge
(cf. A279676), so its intended precise meaning is unclear.
-/

namespace OMA.S_oeis_a109134

/-- The series `Sum_{k>=0} floor((k+1) r) (-x)^k` over `ℝ`. -/
noncomputable def S (r : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (-1 : ℝ) ^ k * (⌊((k : ℝ) + 1) * r⌋ : ℝ)

/-- `c(k)`: the `k`-th coefficient of `1 / S r`. -/
noncomputable def c (r : ℝ) (k : ℕ) : ℝ := PowerSeries.coeff k (S r)⁻¹

theorem main :
    (∀ r : ℝ, r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3) →
      ∃ L : ℝ, Filter.Tendsto (fun k : ℕ => c r (k + 1) / c r k) Filter.atTop (nhds L)) ∧
    ∀ φ : ℝ, 0 < φ → 1 / φ = (φ - 1) ^ 2 →
      ∀ L : ℝ → ℝ, (∀ r : ℝ, r ∈ Set.Ico (3 / 2 : ℝ) (5 / 3) →
        Filter.Tendsto (fun k : ℕ => c r (k + 1) / c r k) Filter.atTop (nhds (L r))) →
      Filter.Tendsto L (nhdsWithin (5 / 3) (Set.Iio (5 / 3))) (nhds φ) := by
  sorry

end OMA.S_oeis_a109134
