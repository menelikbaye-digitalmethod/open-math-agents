import Mathlib
/-! # Weak equivalences of left Bousfield localizations
https://mathoverflow.net/questions/150415 -/
namespace OMA.S_mo_150415
open CategoryTheory HomotopicalAlgebra Limits
universe u
variable {C : Type u} [Category.{u} C]
noncomputable abbrev W (M : ModelCategory C) := @weakEquivalences C _ M.categoryWithWeakEquivalences
noncomputable abbrev Cof (M : ModelCategory C) := @cofibrations C _ M.categoryWithCofibrations
noncomputable abbrev Fib (M : ModelCategory C) := @fibrations C _ M.categoryWithFibrations
/-- Saturation: weak equivalences are exactly detected by invertibility in the
associated homotopy-category localization. -/
def Saturated (M : ModelCategory C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso ((W M).Q.map f) → W M f
/-- The universal-property formulation of left Bousfield localization. -/
def LeftLocalization (A L : ModelCategory C) (S : MorphismProperty C) : Prop :=
  Cof L = Cof A ∧ S ≤ W L ∧ (W L).Q.IsLocalization (W A ⊔ S)
theorem main : ∀ (C : Type u) [Category.{u} C] [HasLimits C] [HasColimits C]
  (A B L : ModelCategory C), Cof B ≤ Cof A → Fib A ≤ Fib B → W A ≤ W B →
  Saturated B → LeftLocalization A L (W B) → W B = W L := by sorry
end OMA.S_mo_150415
