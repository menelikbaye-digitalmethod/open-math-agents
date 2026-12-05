import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-!
MathOverflow 368390. The integration line has real part C > 0, to the right
of the pole at zero. The vertical line is parametrized by C + i y, so the
usual inverse-Mellin prefactor is 1/(2π) after this parametrization.
See https://mathoverflow.net/questions/368390/ and DLMF §2.5.
-/

namespace OMA.S_mo_368390

/-- The order-one modified Bessel function by DLMF 10.27.3 and 10.32.10 at order −1. -/
noncomputable def besselKOne (t : ℝ) : ℝ :=
  t⁻¹ * ∫ u in Ioi (0:ℝ), Real.exp (-u-t^2/(4*u))

noncomputable def besselTail (t : ℝ) : ℝ := ∫ y in Ioi t, y^4*besselKOne y

noncomputable def gammaQuotient (z : ℂ) : ℂ := Complex.Gamma (z+3)*Complex.Gamma (z+2)/z

noncomputable def vertical (C : ℝ) (y : ℝ) : ℂ := (C:ℂ)+(y:ℂ)*Complex.I

noncomputable def contour (C q y : ℝ) : ℂ := gammaQuotient (vertical C y)*(q:ℂ)^(vertical C y)

/-- Absolute integrability of the Bessel weight and the asserted inverse Mellin formula. -/
theorem main :
    IntegrableOn (fun y : ℝ => y^4*besselKOne y) (Ioi (0:ℝ)) ∧
    (∀ (C N n A : ℝ), 0 < C → 0 < N → 0 < n → 0 < A →
      Integrable (contour C (N/(4*Real.pi^2*n*A))) ∧
      ((1/(2*Real.pi):ℝ):ℂ) * (∫ y : ℝ, contour C (N/(4*Real.pi^2*n*A)) y) =
        (besselTail (4*Real.pi*Real.sqrt (n*A/N)):ℂ)/8) := by
  sorry

end OMA.S_mo_368390
