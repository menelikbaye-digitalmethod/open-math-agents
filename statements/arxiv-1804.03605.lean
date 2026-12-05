import Mathlib

/-!
Credit: @ryouiki
Source: https://arxiv.org/abs/1804.03605
-/

namespace OMA.S_arxiv_1804_03605

open MeasureTheory
open scoped ENNReal

/-- The Fourier extension integral for the paraboloid parametrized by `ξ ↦ (‖ξ‖², ξ)`. -/
noncomputable def paraboloidExtension {d : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ξ, Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * f ξ

/-- Stein's paraboloid extension conjecture, as stated in (1.2) of Betsy Stovall's
*Extremizability of Fourier restriction to the paraboloid*. The extension agrees
almost everywhere with the integral on Schwartz functions. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (p p' q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ENNReal.HolderConjugate p p' → (d : ℝ≥0∞) * q = ((d : ℝ≥0∞) + 2) * p' → p < q →
      ∃ E : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ q (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
        ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
          (fun z => E (f.toLp p volume) z) =ᵐ[volume] paraboloidExtension f := by
  sorry

end OMA.S_arxiv_1804_03605
