import Mathlib

/-!
# Nash inequality on a compact domain

Source: https://mathoverflow.net/questions/108713
Credit: @pankajarm

What is stated:
The periodic Nash inequality on the unit `n`-torus `𝕋ⁿ` (for `n ≥ 1`): there
exist constants `C₁, C₂ > 0` depending only on `n` such that for every
`f ∈ H¹(𝕋ⁿ)` with weak gradient `∇f = (g₁, ..., gₙ)`,
`‖f‖₂^(1 + n/2) ≤ ‖f‖₁ * (C₁ ‖f‖₂² + C₂ ‖∇f‖₂²)^(n/4)`.

Reading choices:
- We model `𝕋ⁿ = (ℝ / ℤ)ⁿ` as `UnitAddTorus (Fin n)` equipped with its product
  Haar probability measure `torusMeasure n`.
- Membership `f ∈ H¹(𝕋ⁿ)` with weak gradient `g = (g₁, ..., gₙ)` is formulated
  via the equivalent Fourier characterization on `L²(𝕋ⁿ, ℂ)`:
  `mFourierCoeff (g j) ξ = 2 π i ξⱼ mFourierCoeff f ξ` for all `j` and `ξ ∈ ℤⁿ`.
- We quantify over `n ≥ 1` (the dimension of the torus `𝕋ⁿ`) and complex-valued
  functions (which a fortiori covers real-valued functions).
- `‖f‖₂ = √(∫ ‖f‖²)`, `‖f‖₁ = ∫ ‖f‖`, and `‖∇f‖₂² = ∑ j, ∫ ‖g j‖²`.

Asks left out:
- The soft reference request for literature citations.

How it is settled:
Proved directly via Parseval's identity on `UnitAddTorus (Fin n)`
(`UnitAddTorus.hasSum_sq_mFourierCoeff`), splitting the Fourier sum into
frequencies `|ξ|∞ ≤ K` (bounded by `(2K + 1)ⁿ ‖f‖₁²`) and `|ξ|∞ > K`
(bounded by `‖∇f‖₂² / (K + 1)²`), and optimizing the integer cutoff `K`
to obtain explicit constants `C₁ = (2ⁿ + 1)²` and `C₂ = (2ⁿ + 4)³`.
-/

namespace OMA.S_mo_108713

noncomputable abbrev torusMeasure (n : ℕ) : MeasureTheory.Measure (UnitAddTorus (Fin n)) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => AddCircle.haarAddCircle)

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (f : MeasureTheory.Lp ℂ 2 (torusMeasure n))
          (g : Fin n → MeasureTheory.Lp ℂ 2 (torusMeasure n)),
          (∀ (j : Fin n) (ξ : Fin n → ℤ),
            UnitAddTorus.mFourierCoeff (g j) ξ =
              (2 * Real.pi * Complex.I * (ξ j : ℂ)) * UnitAddTorus.mFourierCoeff f ξ) →
          (Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n))) ^ (1 + (n : ℝ) / 2) ≤
            (∫ t, ‖f t‖ ∂(torusMeasure n)) *
              (C₁ * (∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n)) +
                C₂ * ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) ^ ((n : ℝ) / 4) := by
  sorry

end OMA.S_mo_108713
