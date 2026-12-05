import Mathlib

/-! # Projective resolution of a dual coefficient system
Source: https://mathoverflow.net/questions/402202

A covariant rational coefficient system admits a projective resolution.
We state the result for any small indexing category, hence in particular
for the orbit category of a finite group. No contravariance is required.
-/
namespace OMA.S_mo_402202
open CategoryTheory

theorem main : ∀ (C : Type) [SmallCategory C] (V : C ⥤ ModuleCat.{0} ℚ),
    Nonempty (ProjectiveResolution V) := by sorry
end OMA.S_mo_402202
