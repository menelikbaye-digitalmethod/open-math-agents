import Mathlib

/-!
# About BMO space on smooth open bounded domain

Source: https://mathoverflow.net/questions/483848 (Guy Fsone, 9 December 2024).
Credit: @Andyi955

This file formalizes Question 1 of the MathOverflow post: whether the full BMO seminorm
`|u|_{BMO(Ω)}` (supremum of mean oscillations over `Ω ∩ B_r(x₀)` for all `x₀ ∈ Ω` and `r > 0`)
and the interior BMO seminorm `|u|^*_{BMO(Ω)}` (supremum of mean oscillations over balls
`B_r(x₀) ⊆ Ω`) are equivalent on every open domain `Ω ⊆ ℝ^d` that is a `d`-set.

Following the post verbatim, an open domain `Ω ⊆ ℝ^d` (nonempty, open, and connected) is a
`d`-set if there exists `c > 0` such that `|Ω ∩ B_r(a)| ≥ c r^d` for all `a ∈ Ω` and `r > 0`.
Because Lean's Bochner integral defaults to `0` on non-integrable functions, membership in
`BMO(Ω)` requires `u` to be locally integrable on `Ω`, integrable on every `Ω ∩ B_r(x₀)`
(`x₀ ∈ Ω`, `r > 0`) so each integral average is well-defined, and to have finite BMO seminorm.

Not stated here: Question 2 of the post (whether the John-Nirenberg inequality holds on
`(BMO(Ω), |·|_{BMO(Ω)})` for balls `B ⊂ Ω`).
-/

namespace OMA.S_mo_483848

open MeasureTheory
open scoped ENNReal

/-- The mean oscillation of `u` over a set `S ⊆ ℝ^d` with respect to Lebesgue measure. -/
noncomputable def meanOsc {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨍ x in S, |u x - ⨍ z in S, u z|

/-- The full BMO seminorm `|u|_{BMO(Ω)}` taking the supremum over all `x₀ ∈ Ω` and `r > 0`. -/
noncomputable def bmoSeminorm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin d)) (_ : x₀ ∈ Ω) (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal (meanOsc u (Ω ∩ Metric.ball x₀ r))

/-- The interior BMO seminorm `|u|^*_{BMO(Ω)}` taking the supremum over all balls `B_r(x₀) ⊆ Ω`. -/
noncomputable def bmoStarSeminorm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : 0 < r) (_ : Metric.ball x₀ r ⊆ Ω),
    ENNReal.ofReal (meanOsc u (Metric.ball x₀ r))

/-- `Ω ⊆ ℝ^d` is a `d`-set in the sense of the post: there exists `c > 0` such that
`|Ω ∩ B_r(a)| ≥ c * r^d` for all `a ∈ Ω` and `r > 0`. -/
def IsDSet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a ∈ Ω, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (c * r ^ d) ≤ volume (Ω ∩ Metric.ball a r)

/-- Membership in `BMO(Ω)`: locally integrable on `Ω`, integrable on every `Ω ∩ B_r(x₀)`,
and having finite full BMO seminorm. -/
def InBMO {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    (∀ x₀ ∈ Ω, ∀ r : ℝ, 0 < r → IntegrableOn u (Ω ∩ Metric.ball x₀ r) volume) ∧
    bmoSeminorm Ω u < ⊤

/-- Question 1 of MathOverflow 483848: for every open connected `d`-set `Ω ⊆ ℝ^d`, is there a
constant `C > 0` such that `|u|_{BMO(Ω)} ≤ C |u|^*_{BMO(Ω)}` for all `u ∈ BMO(Ω)`? -/
theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen Ω → IsConnected Ω → IsDSet Ω →
          ∃ C : ℝ, 0 < C ∧
            ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
              InBMO Ω u →
                bmoSeminorm Ω u ≤ ENNReal.ofReal C * bmoStarSeminorm Ω u := by
  sorry

end OMA.S_mo_483848
