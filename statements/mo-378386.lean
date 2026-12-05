import Mathlib

/-!
# What is the definition of this function?

Source: https://mathoverflow.net/questions/378386
Credit: @marcusbuffett
-/

namespace OMA.S_mo_378386

open scoped BigOperators

open scoped ContDiff

def smoothFunctions (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (0 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' c f hf := (show ContDiff ℝ ∞ f from hf).const_smul c

-- A linear section of the quotient identifies the transverse directions
-- with a complement of F in E.
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (sectionMap : (E ⧸ F) →ₗ[ℝ] E),
    F.mkQ.comp sectionMap = LinearMap.id →
    ∃! D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ] Module.End ℝ (smoothFunctions E),
      ∀ v f x, ((D (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) f).val x =
        fderiv ℝ f.val x (sectionMap v) := by
  sorry

end OMA.S_mo_378386
