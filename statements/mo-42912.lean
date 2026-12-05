import Mathlib
/-! # Symmetric monoidal structure on cosimplicial spaces
https://mathoverflow.net/questions/42912 -/
namespace OMA.S_mo_42912
open CategoryTheory MonoidalCategory
-- Cumulative coordinates: each cut records the total mass of its upper segment.
abbrev Cut (n : SimplexCategory) := Fin (n.len+1) →o Fin 2
abbrev simplex (n : SimplexCategory) := {x : Cut n → ℝ // Monotone x ∧ x (OrderHom.const _ 0) = 0 ∧ x (OrderHom.const _ 1) = 1}
def delta : SimplexCategory ⥤ TopCat where
  obj n := TopCat.of (simplex n)
  map f := TopCat.ofHom ⟨fun x => ⟨fun c => x.val (c.comp f.toOrderHom), fun _ _ h => x.property.1 (fun i => h _), x.property.2.1, x.property.2.2⟩, continuous_induced_rng.mpr (continuous_pi fun c => (continuous_apply (c.comp f.toOrderHom)).comp continuous_subtype_val)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- Already the necessary unit isomorphism for the left adjoint (simplex times space) is impossible.
theorem main : ¬ ∃ m : MonoidalCategory (SimplexCategory ⥤ TopCat), letI := m; Nonempty (𝟙_ (SimplexCategory ⥤ TopCat) ≅ delta) := by sorry
end OMA.S_mo_42912
