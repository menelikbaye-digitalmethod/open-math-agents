import Mathlib

/-!
# Interpolation in Sobolev spaces

Source: https://mathoverflow.net/questions/258190

Question (MathOverflow 258190). Let `H^s` (`0 ≤ s < ∞`) be the `L²`-based Sobolev space of
functions on `ℝ^d` such that `ξ ↦ (1 + ‖ξ‖^2)^(s/2) * f̂(ξ) ∈ L²(ℝ^d)`. Let `r₁, r₂, p₁, p₂ ≥ 0`
and let `T` be a linear operator satisfying `T : H^{r₁} → H^{r₂}` with bound `C₁` and
`T : H^{p₁} → H^{p₂}` with bound `C₂`.
- Question 1 asks for a reference for the Lemma that when `r₂ = r₁`, `p₂ = p₁`, and
  `s₁ = θ r₁ + (1 - θ) p₁` (`θ ∈ [0, 1]`), `T : H^{s₁} → H^{s₁}` with norm `≤ C₁^θ C₂^(1-θ)`.
- Question 2 asks whether there is a result in the general case `r₁ ≠ r₂`, `p₁ ≠ p₂`.

`main` states the affirmative general complex interpolation theorem covering both Question 1
(when `r₂ = r₁` and `p₂ = p₁`) and Question 2 (for arbitrary `r₁, r₂, p₁, p₂ ≥ 0`): with
`s₁ = θ r₁ + (1 - θ) p₁` and `s₂ = θ r₂ + (1 - θ) p₂`, `T` maps `H^{s₁}` into `H^{s₂}` with
`‖T f‖_{H^{s₂}} ≤ C₁^θ C₂^(1-θ) ‖f‖_{H^{s₁}}`. The reference request in Question 1 is omitted.

Encoding notes:
- `H^s(ℝ^d)` for `s ≥ 0` is a subspace of `L²(ℝ^d)` (`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`),
  defined using Mathlib's `L²` Fourier transform `𝓕` (`MeasureTheory.Lp.fourierTransformₗᵢ`).
- Since `H^{r₁} + H^{p₁} = H^{min r₁ p₁} ⊆ L²(ℝ^d)`, any `ℂ`-linear operator defined on
  `H^{r₁} + H^{p₁}` extends algebraically to a `ℂ`-linear map `T : L²(ℝ^d) →ₗ[ℂ] L²(ℝ^d)` without
  requiring `L²` boundedness.
-/

namespace OMA.S_mo_258190

open MeasureTheory FourierTransform

/-- The `L²` space of complex-valued functions on `ℝ^d` with respect to Lebesgue measure. -/
noncomputable abbrev L2Rd (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The frequency-weighted Fourier transform `ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • (𝓕 f) ξ`
defining the `L²`-based Sobolev space `H^s(ℝ^d)`. -/
noncomputable def sobolevWeighted {d : ℕ} (s : ℝ) (f : L2Rd d) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • ((𝓕 f : L2Rd d) ξ)

/-- Membership in the `L²`-based Sobolev space `H^s(ℝ^d)`:
`ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • (𝓕 f) ξ` lies in `L²(ℝ^d)`. -/
def MemSobolev {d : ℕ} (s : ℝ) (f : L2Rd d) : Prop :=
  MemLp (sobolevWeighted s f) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The `H^s(ℝ^d)` Sobolev norm `‖ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • (𝓕 f) ξ‖_{L²}`. -/
noncomputable def sobolevNorm {d : ℕ} (s : ℝ) (f : L2Rd d) : ℝ :=
  (eLpNorm (sobolevWeighted s f) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal

/-- Complex interpolation for `L²`-based Sobolev spaces `H^s(ℝ^d)`: if a `ℂ`-linear operator `T`
satisfies `‖T f‖_{H^{r₂}} ≤ C₁ ‖f‖_{H^{r₁}}` and `‖T f‖_{H^{p₂}} ≤ C₂ ‖f‖_{H^{p₁}}`, then for
every `θ ∈ [0, 1]` with `s₁ = θ r₁ + (1 - θ) p₁` and `s₂ = θ r₂ + (1 - θ) p₂`, `T` maps `H^{s₁}`
into `H^{s₂}` with `‖T f‖_{H^{s₂}} ≤ C₁ ^ θ * C₂ ^ (1 - θ) * ‖f‖_{H^{s₁}}`. -/
theorem main :
    ∀ (d : ℕ) (r₁ r₂ p₁ p₂ θ C₁ C₂ : ℝ),
      0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ p₁ → 0 ≤ p₂ →
      0 ≤ θ → θ ≤ 1 → 0 ≤ C₁ → 0 ≤ C₂ →
      ∀ (T : L2Rd d →ₗ[ℂ] L2Rd d),
        (∀ f : L2Rd d,
          MemSobolev r₁ f →
            MemSobolev r₂ (T f) ∧ sobolevNorm r₂ (T f) ≤ C₁ * sobolevNorm r₁ f) →
        (∀ f : L2Rd d,
          MemSobolev p₁ f →
            MemSobolev p₂ (T f) ∧ sobolevNorm p₂ (T f) ≤ C₂ * sobolevNorm p₁ f) →
        ∀ f : L2Rd d,
          MemSobolev (θ * r₁ + (1 - θ) * p₁) f →
            MemSobolev (θ * r₂ + (1 - θ) * p₂) (T f) ∧
            sobolevNorm (θ * r₂ + (1 - θ) * p₂) (T f) ≤
              C₁ ^ θ * C₂ ^ (1 - θ) * sobolevNorm (θ * r₁ + (1 - θ) * p₁) f := by
  sorry

end OMA.S_mo_258190
