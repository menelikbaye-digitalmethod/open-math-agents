import Mathlib

/-!
# MathOverflow 89446: area is discontinuous in the 2-variation seminorm

Source: https://mathoverflow.net/questions/89446

The question asks for a sequence of closed piecewise smooth curves
`α_n : [0,1] → ℝ²` whose `2`-variation tends to `0` while the `liminf` of the
areas enclosed by the curves is positive.

Translation choices:
* The plane `ℝ²` is modelled by `ℂ` (so `‖·‖` is the Euclidean norm). A curve is a
  map `γ : ℝ → ℂ`; only its values on `[0,1]` are used.
* `IsPiecewiseSmoothClosed γ`: there is a partition `0 = s₀ < s₁ < ⋯ < sₘ = 1`
  such that `γ` is `C^∞` on each closed piece `[sᵢ, sᵢ₊₁]`, and `γ 0 = γ 1`.
* `pVariation p γ` is the `p`-variation seminorm: the supremum over all
  partitions `0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = 1` of `(∑ |γ(tᵢ₊₁) - γ(tᵢ)|^p)^(1/p)`,
  taken in `ℝ≥0∞` so that an unbounded supremum is `∞` (not a junk value).
* The enclosed area is the signed area given by Green's formula,
  `(1/2) ∫₀¹ (x y' - y x') dt` with `x = Re γ`, `y = Im γ`. For a self-intersecting
  closed curve this is the integral of the winding number, the standard meaning
  of enclosed area (Lévy area) in rough path theory.
* `liminf_n area(γ n) > 0` is written as: there is `c > 0` with `c ≤ area(γ n)`
  for all large `n`.
-/

namespace OMA.S_mo_89446

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- `γ` is a closed piecewise smooth curve on `[0,1]`: `C^∞` on each closed piece
of some finite partition `0 = s₀ < ⋯ < sₘ = 1`, and `γ 0 = γ 1`. -/
def IsPiecewiseSmoothClosed (γ : ℝ → ℂ) : Prop :=
  (∃ (m : ℕ) (s : Fin (m + 1) → ℝ), StrictMono s ∧ s 0 = 0 ∧ s (Fin.last m) = 1 ∧
      ∀ i : Fin m, ContDiffOn ℝ ∞ γ (Set.Icc (s i.castSucc) (s i.succ))) ∧
    γ 0 = γ 1

/-- The `p`-variation seminorm of `γ` on `[0,1]`: the supremum over all partitions
`0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = 1` of `(∑ ‖γ (tᵢ₊₁) - γ (tᵢ)‖ ^ p) ^ (1/p)`. -/
noncomputable def pVariation (p : ℝ) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : Monotone t) (_ : t 0 = 0) (_ : t (Fin.last n) = 1),
    ENNReal.ofReal ((∑ i : Fin n, ‖γ (t i.succ) - γ (t i.castSucc)‖ ^ p) ^ (1 / p))

/-- The (signed) area enclosed by the closed curve `γ` on `[0,1]`, by Green's formula
`(1/2) ∫₀¹ (x y' - y x') dt`. -/
noncomputable def enclosedArea (γ : ℝ → ℂ) : ℝ :=
  (1 / 2) * ∫ t in (0 : ℝ)..1,
    ((γ t).re * deriv (fun s => (γ s).im) t - (γ t).im * deriv (fun s => (γ s).re) t)

/-- There is a sequence of closed piecewise smooth curves whose `2`-variation tends to
`0` while the `liminf` of their enclosed areas is positive. -/
theorem main :
    ∃ γ : ℕ → ℝ → ℂ, (∀ n, IsPiecewiseSmoothClosed (γ n)) ∧
      Tendsto (fun n => pVariation 2 (γ n)) atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ enclosedArea (γ n) := by
  sorry

end OMA.S_mo_89446
