import Mathlib

/-!
# Maximal function in Orlicz space

Source: https://mathoverflow.net/questions/421597
Credit: @Andyi955

For a locally integrable function `f : ℝ^n → ℝ` (`n ≥ 1`), the centered Hardy-Littlewood
maximal function is
`Mf(x) = sup_{r > 0} (1 / |B(x, r)|) ∫_{B(x, r)} |f(y)| dy`.

By Stein's theorem (1969), if `Mf` is locally integrable on `ℝ^n`, then `f` belongs locally
to the Zygmund space `L^1 log L`. The MathOverflow question asks whether strengthening the
assumption to `Mf ∈ L^1 (log L)^t` for `t ≥ 0` implies `f ∈ L^1 (log L)^{1 + t}`.

Because `Mf` is never globally in `L^1(ℝ^n)` for a non-zero function (it decays at most
like `|x|^{-n}` at infinity), the statement is formulated in the standard local Orlicz
setting: for every compact subset `K ⊆ ℝ^n`, finiteness of `∫_K Mf (log_+ Mf)^t` implies
finiteness of `∫_K |f| (log_+ |f|)^{1 + t}`.
-/

namespace OMA.S_mo_421597

open MeasureTheory

/-- The centered Hardy-Littlewood maximal function on `ℝ^n`, taking values in `[0, ∞]`. -/
noncomputable def hardyLittlewoodMaximal {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ (r : ℝ) (_ : 0 < r),
    (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ENNReal.ofReal |f y|

/-- The Orlicz weight `u ↦ u * (max 0 (log u))^s` on `[0, ∞]`, mapping `∞` to `∞`
and reducing to `u` when `s = 0`. -/
noncomputable def xLogPow (s : ℝ) (u : ENNReal) : ENNReal :=
  if u = ⊤ then ⊤
  else u * ENNReal.ofReal ((max 0 (Real.log u.toReal)) ^ s)

/-- If `f ∈ L^1_loc(ℝ^n)` (`n ≥ 1`) and `t ≥ 0` satisfy `Mf ∈ (L^1 log^t L)_loc(ℝ^n)`,
then `f ∈ (L^1 log^{1 + t} L)_loc(ℝ^n)`. -/
theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (t : ℝ), 0 ≤ t →
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
      LocallyIntegrable f volume →
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∫⁻ x in K, xLogPow t (hardyLittlewoodMaximal f x) ∂volume < ⊤) →
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∫⁻ x in K, xLogPow (1 + t) (ENNReal.ofReal |f x|) ∂volume < ⊤) := by
  sorry

end OMA.S_mo_421597
