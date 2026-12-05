import Mathlib
/-! # Is the Fourier multiplier justified for any real function G?
https://mathoverflow.net/questions/437597

Necessary momentum-space mapping property in dimension one (Plancherel): even for
bounded symbols, is multiplication by G(p²) defined on the whole Fourier L² space?
-/
namespace OMA.S_mo_437597
open MeasureTheory
open scoped NNReal
theorem main : ∀ G : ℝ≥0 → ℝ, (∀ y, |G y| ≤ 1) →
    ∀ f : ℝ → ℂ, MemLp f 2 volume →
      MemLp (fun p : ℝ => (G ⟨p^2, sq_nonneg p⟩ : ℂ) * f p) 2 volume := by sorry
end OMA.S_mo_437597
