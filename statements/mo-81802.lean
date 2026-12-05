import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Does such a smooth function exist?

Source: https://mathoverflow.net/questions/81802 (flavio, 24 November 2011).
Credit: @yhay81

The question asks for a `C^∞` map `g : ℝ³ → ℝ³` with `g x = 0` for `|x| ≤ 1` and `g x = x` for
`|x| ≥ 2` such that, for some constant `C > 0` and each `j = 1, 2, 3`,
`∑ₖ |∂² gₖ / ∂xⱼ ∂xₖ| ≤ C ∑ᵢ |∂ gᵢ / ∂xᵢ|`.
It is stated here exactly as asked: `ℝ³` is `EuclideanSpace ℝ (Fin 3)` with the Euclidean norm
`|x|`, the inequality is required at every point `x` and for every `j`, with one constant `C`.
`partialD f j x` is the partial derivative of `f : ℝ³ → ℝ` in the `j`-th coordinate at `x`.
-/

namespace OMA.S_mo_81802

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The partial derivative `∂f/∂x_j` of `f : ℝ³ → ℝ` at `x`. -/
noncomputable def partialD (f : E3 → ℝ) (j : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- There is such a smooth function `g`. -/
theorem main :
    ∃ g : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x : E3, ‖x‖ ≤ 1 → g x = 0) ∧
      (∀ x : E3, 2 ≤ ‖x‖ → g x = x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (x : E3) (j : Fin 3),
        ∑ k : Fin 3, |partialD (partialD (fun y => g y k) k) j x| ≤
          C * ∑ i : Fin 3, |partialD (fun y => g y i) i x| := by
  sorry

end OMA.S_mo_81802
