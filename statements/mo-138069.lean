import Mathlib

/-!
# Zeros between local extrema of `Re ζ` and `Im ζ` in the left half of the critical strip

Source: https://mathoverflow.net/questions/138069
Credit: @petepp2

Conjecture (based on numerical evidence): fix `0 ≤ σ ≤ 1/2` and let `t > 0`. Between consecutive
local extrema of `t ↦ Re ζ(σ + it)` (resp. `Im ζ(σ + it)`) there is always a zero of
`Re ζ(σ + it)` (resp. `Im ζ(σ + it)`). It is false for `σ > 1/2`.

We state the conjecture: if `0 < t₁ < t₂` are local extrema of the function with no local extremum
strictly between them, then the function vanishes somewhere in `[t₁, t₂]`.
-/

namespace OMA.S_mo_138069

/-- The property: between consecutive local extrema (at positive arguments) of `g` there is a
zero of `g`. -/
def ZeroBetweenExtrema (g : ℝ → ℝ) : Prop :=
  ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → IsLocalExtr g t₁ → IsLocalExtr g t₂ →
    (∀ t ∈ Set.Ioo t₁ t₂, ¬ IsLocalExtr g t) → ∃ t ∈ Set.Icc t₁ t₂, g t = 0

/-- MathOverflow 138069: for `0 ≤ σ ≤ 1/2`, both `t ↦ Re ζ(σ + it)` and `t ↦ Im ζ(σ + it)` have a
zero between any two consecutive local extrema. -/
theorem main : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 2 →
    ZeroBetweenExtrema (fun t => (riemannZeta (σ + t * Complex.I)).re) ∧
    ZeroBetweenExtrema (fun t => (riemannZeta (σ + t * Complex.I)).im) := by
  sorry

end OMA.S_mo_138069
