import Mathlib

/-!
# MathOverflow 363061: Subharmonic functions with reasonably non absolute continuous laplacian

Source: https://mathoverflow.net/questions/363061
Credit: @YevhenDiachenko0

The question: does there exist a compactly supported measure `μ` in the plane `ℝ²` such that
1) points have `μ`-measure zero, and
2) if `Δu = μ`, then the polar set of `u` (the set of points where `u = -∞`) has positive
   `μ`-measure?

Conventions.
* The plane `ℝ²` with its Euclidean norm is `ℂ`. A measure is a (positive) Borel measure; it is
  required to be finite, and compactly supported means that the complement of some compact set is
  `μ`-null.
* Note (a) of the post says that condition 2) does not depend on the choice of `u`, since two
  solutions differ by a harmonic function. We therefore take the canonical solution, the
  logarithmic potential `p(z) = ∫ log |z - w| dμ(w)` (so `Δp = 2π μ`; the constant factor does
  not change the polar set). As `μ` is finite with compact support, the positive part of
  `log |z - w|` is `μ`-integrable for every `z`, so `p(z) = -∞` exactly when the integral of the
  negative part, `∫ max(-log |z - w|, 0) dμ(w)`, is infinite; this is the `lintegral` below.
* `Real.log 0 = 0` in Lean, which changes the integrand only at the single point `w = z`, a
  `μ`-null set by condition 1).
* The polar set is not required to be measurable; `μ` of it is the outer measure.
-/

namespace OMA.S_mo_363061

open MeasureTheory

theorem main : ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ (∃ K : Set ℂ, IsCompact K ∧ μ Kᶜ = 0) ∧
    (∀ z : ℂ, μ {z} = 0) ∧
    0 < μ {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂μ = ⊤} := by
  sorry

end OMA.S_mo_363061
