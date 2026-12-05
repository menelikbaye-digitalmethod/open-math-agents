import Mathlib

/-!
# MathOverflow 308811: Maximal ergodic theorem on some dyadic intervals

Source: https://mathoverflow.net/questions/308811
Credit: @YevhenDiachenko0

For a probability space `(Ω, μ)`, a measure preserving map `T` and an integrable `f`, the post
recalls the maximal ergodic theorem (MET): `μ{M(f) > t} ≤ ∫_1^∞ μ{|f| > t u / 2} du` for all
`t > 0`, and asks whether (MET) still holds with `M` replaced, for a fixed `ℓ ≥ 1`, by
`M_ℓ(f) = sup_{n ≥ 1} 2^{-n} |∑_{i = (2ℓ-1) 2^n}^{2ℓ 2^n} f ∘ T^i|`.

Conventions. `M_ℓ(f)` is an extended nonnegative real (`ENNReal`); the right-hand side is the
Lebesgue integral over `(1, ∞)` of the `ENNReal`-valued function `u ↦ μ{|f| > t u / 2}`.
The sum displayed in the post includes both end points and so has `2^n + 1` terms although it
is normalised by `2^{-n}`; this may be an off-by-one slip for the block of exactly `2^n` terms
`(2ℓ-1) 2^n ≤ i < 2ℓ 2^n`. Both readings are covered: `MET 1` is the claim with the sum exactly
as displayed, `MET 0` the claim with the half-open block, and `main` says that the answer is
yes under at least one of the two readings (so its negation says (MET) fails under both).
-/

namespace OMA.S_mo_308811

open MeasureTheory

/-- `M_ℓ(f)(ω) = sup_{n ≥ 1} 2^{-n} |∑ f (T^i ω)|`, the sum over
`(2ℓ-1) 2^n ≤ i < 2ℓ 2^n + e`. For `e = 1` this is the sum displayed in the post (both end
points included), for `e = 0` the block of exactly `2^n` terms. -/
noncomputable def maxFun {Ω : Type} (e ℓ : ℕ) (T : Ω → Ω) (f : Ω → ℝ) (ω : Ω) : ENNReal :=
  ⨆ n : ℕ, ⨆ _ : 1 ≤ n,
    ENNReal.ofReal
      (|∑ i ∈ Finset.Ico ((2 * ℓ - 1) * 2 ^ n) (2 * ℓ * 2 ^ n + e), f (T^[i] ω)| / 2 ^ n)

/-- (MET) with `M` replaced by `M_ℓ`, for every `ℓ ≥ 1`, every probability space, every
measure preserving map, every integrable `f` and every `t > 0`. -/
def MET (e : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω),
    MeasurePreserving T μ μ → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ f : Ω → ℝ, Integrable f μ → ∀ t : ℝ, 0 < t →
      μ {ω | ENNReal.ofReal t < maxFun e ℓ T f ω} ≤
        ∫⁻ u in Set.Ioi (1 : ℝ), μ {ω | t * u / 2 < |f ω|}

theorem main : MET 1 ∨ MET 0 := by
  sorry

end OMA.S_mo_308811
