import Mathlib

/-!
# A monotonicity property of Laurent polynomials along circles

Source: https://mathoverflow.net/questions/262805
Credit: Sudharsan Rajendiran

Let `L(z) = ∑_{j=-r}^{s} a_j z^j` be a Laurent polynomial with real coefficients such that
`L⁻¹(ℝ) ⊆ ℂ ∖ {0}` contains a Jordan curve `γ`. Put `ρ_* = min |γ|` and `ρ^* = max |γ|`.
For `ρ ∈ (ρ_*, ρ^*)` let `0 = θ_0 < θ_1 < … < θ_{k+1} = π` be the angles in `[0, π]` with
`ρ e^{iθ_j}` on the curve (together with the two real-axis angles `0` and `π`, as in the
question). The asker conjectures (from numerical evidence; the question is unanswered) that
`L(ρ e^{iθ_0}), …, L(ρ e^{iθ_{k+1}})` is either strictly increasing or strictly decreasing.

Conventions:
* The Jordan curve is a continuous injective map `γ : Circle → ℂ` whose image avoids `0` and
  lies in `L⁻¹(ℝ)`, i.e. `Im L(γ t) = 0`. The asker notes there is at most one such curve.
* `ρ_* < ρ < ρ^*` is written as: some point of the curve has modulus `< ρ` and some has
  modulus `> ρ` (the minimum and maximum of `|γ|` are attained on the compact circle).
* The angles considered are `θ = 0`, `θ = π`, and every `θ ∈ [0, π]` with `ρ e^{iθ}` on the
  curve; at all of these `L(ρ e^{iθ})` is real, and the claim is that its real part is strictly
  monotone in `θ` on this set.
* Added hypothesis: `L` is not constant (some `a_j ≠ 0` with `j ≠ 0`). For constant `L` the
  conjecture fails trivially, since every circle lies in `L⁻¹(ℝ)` and the values are all equal.
-/

namespace OMA.S_mo_262805

/-- The Laurent polynomial `L(z) = ∑_{j=-r}^{s} a_j z^j` with real coefficients `a`. -/
noncomputable def L (r s : ℕ) (a : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(r : ℤ)) (s : ℤ), (a j : ℂ) * z ^ j

/-- The angles `θ ∈ [0, π]` considered on the circle of radius `ρ`: `0`, `π`, and those with
`ρ e^{iθ}` on the curve `γ`. -/
def angles (γ : Circle → ℂ) (ρ : ℝ) : Set ℝ :=
  {θ | θ ∈ Set.Icc 0 Real.pi ∧
    (θ = 0 ∨ θ = Real.pi ∨ (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Set.range γ)}

/-- The (real part of the) value of `L` at `ρ e^{iθ}`. -/
noncomputable def val (r s : ℕ) (a : ℤ → ℝ) (ρ θ : ℝ) : ℝ :=
  (L r s a ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re

theorem main :
    ∀ (r s : ℕ) (a : ℤ → ℝ),
      (∃ j ∈ Finset.Icc (-(r : ℤ)) (s : ℤ), j ≠ 0 ∧ a j ≠ 0) →
      ∀ γ : Circle → ℂ, Continuous γ → Function.Injective γ →
        (∀ t, γ t ≠ 0 ∧ (L r s a (γ t)).im = 0) →
        ∀ ρ : ℝ, (∃ t₁ t₂ : Circle, ‖γ t₁‖ < ρ ∧ ρ < ‖γ t₂‖) →
          (StrictMonoOn (val r s a ρ) (angles γ ρ) ∨
            StrictAntiOn (val r s a ρ) (angles γ ρ)) := by
  sorry

end OMA.S_mo_262805
