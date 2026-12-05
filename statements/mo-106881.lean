import Mathlib

/-!
# Sharp constant in the mean-subtracted L² plus curl inequality

Source: https://mathoverflow.net/questions/106881

The squared inequality holds with constant 1 on each bounded domain of
positive volume, for any square-integrable curl. The upper bound even
holds for an arbitrary second field. A smooth curl-free affine field of
zero mean saturates the bound with positive energy. Thus partitioning a
domain cannot lower the uniform constant in the inequality from the question.
-/

namespace OMA.S_mo_106881

open MeasureTheory

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def average (μ : Measure Space) (u : Space → Space) : Space :=
  (μ.real Set.univ)⁻¹ • ∫ x, u x ∂μ

noncomputable def coordinateDerivative (u : Space → Space) (x : Space) (i j : Fin 3) : ℝ :=
  (fderiv ℝ u x (PiLp.single 2 i 1)) j

noncomputable def curl (u : Space → Space) (x : Space) : Space :=
  WithLp.toLp 2 ![coordinateDerivative u x 1 2 - coordinateDerivative u x 2 1,
                 coordinateDerivative u x 2 0 - coordinateDerivative u x 0 2,
                 coordinateDerivative u x 0 1 - coordinateDerivative u x 1 0]

theorem main : ∀ Ω : Set Space, Bornology.IsBounded Ω →
    0 < ((volume : Measure Space).restrict Ω).real Set.univ →
    let μ := (volume : Measure Space).restrict Ω
    (∀ u w : Space → Space,
      Integrable u μ → Integrable (fun x => ‖u x‖ ^ 2) μ →
      Integrable (fun x => ‖w x‖ ^ 2) μ →
      (∫ x, ‖u x - average μ u‖ ^ 2 ∂μ) ≤
        (∫ x, ‖u x‖ ^ 2 ∂μ) + ∫ x, ‖w x‖ ^ 2 ∂μ) ∧
    (∃ u : Space → Space, ContDiff ℝ ⊤ u ∧ Integrable u μ ∧
      Integrable (fun x => ‖u x‖ ^ 2) μ ∧
      average μ u = 0 ∧ (∀ x, curl u x = 0) ∧
      0 < ∫ x, ‖u x‖ ^ 2 ∂μ) := by
  sorry

end OMA.S_mo_106881
