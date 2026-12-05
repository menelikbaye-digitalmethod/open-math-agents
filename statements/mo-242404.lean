import Mathlib

/-!
# The reduced Mahler measure after integral linear substitution

Anton, MathOverflow 242404 (June 2016), https://mathoverflow.net/questions/242404,
CC BY-SA 3.0; Gerry Myerson notes the absolute value on the scalar factor.
Formalization: @AndrewG179. We give a determinant-dependent upper bound
as requested, not an evaluation of the infimum. For a factor `u*x+v*y`,
its Mahler measure is `max ‖u‖ ‖v‖`; this homogeneous version of the
source's root formula also covers a transformed factor proportional to `y`.
The product has the indicated nonzero leading scalar and distinct roots,
equivalently nonzero discriminant. The infimum is taken over all integral
unimodular changes of variables, including determinant minus one.
-/
namespace OMA.S_mo_242404

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Unimod := Matˣ

/-- Measure of `a * ∏ᵢ (x-zᵢ*y)` after substituting the rows of `C`. -/
noncomputable def measure {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (C : Mat) : ℝ :=
  ‖a‖ * ∏ i, max ‖(C 0 0 : ℂ) - z i * (C 1 0 : ℂ)‖
                    ‖(C 0 1 : ℂ) - z i * (C 1 1 : ℂ)‖

noncomputable def reduced {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (C : Mat) : ℝ :=
  ⨅ U : Unimod, measure a z (C * (U : Mat))

theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ a : ℂ, a ≠ 0 → ∀ z : Fin d → ℂ,
    Function.Injective z → ∀ B : Mat, 1 < |B.det| →
    reduced a z B ≤ ((|B.det| : ℤ) : ℝ) ^ d * reduced a z 1 := by
  sorry

end OMA.S_mo_242404
