import Mathlib

/-! # Writting the Floer map in local coordinates using the exponential chart
Source: https://mathoverflow.net/questions/410460
-/
namespace OMA.S_mo_410460
/-- Independence of the linearization of a section at a zero under changes of
exponential chart and smooth fiber identification. The domain and target are
the normed local models, `F` is the fixed section, `e₁` and `e₂` are the two
charts expressed in a reference chart, and `P₁` and `P₂` are the inverse
fiber identifications expressed in a reference trivialization. -/
theorem main :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (F : E → Y) (D : E →L[ℝ] Y)
      (e₁ e₂ : E → E) (P₁ P₂ : E → Y →L[ℝ] Y),
      F 0 = 0 → HasFDerivAt F D 0 →
      e₁ 0 = 0 → e₂ 0 = 0 →
      HasFDerivAt e₁ (ContinuousLinearMap.id ℝ E) 0 →
      HasFDerivAt e₂ (ContinuousLinearMap.id ℝ E) 0 →
      P₁ 0 = ContinuousLinearMap.id ℝ Y →
      P₂ 0 = ContinuousLinearMap.id ℝ Y →
      DifferentiableAt ℝ P₁ 0 → DifferentiableAt ℝ P₂ 0 →
      HasFDerivAt (fun ξ => P₁ ξ (F (e₁ ξ))) D 0 ∧
      HasFDerivAt (fun ξ => P₂ ξ (F (e₂ ξ))) D 0 := by
  sorry
end OMA.S_mo_410460
