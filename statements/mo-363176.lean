import Mathlib
/-! # Accessible 2-category of presheaves
Source: https://mathoverflow.net/questions/363176

For a locally `u`-small category `A`, the underlying ordinary category of
`Cat.{u,u}`-valued presheaves has natural transformations as its morphisms.
It need not be `u`-accessible: even local `u`-smallness can fail. We also
state the corresponding failure of Mathlib's accessibility predicate.
-/
universe u
namespace OMA.S_mo_363176
open CategoryTheory
theorem main :
    LocallySmall.{u} (Discrete (Type u)) ∧
    ¬ LocallySmall.{u} ((Discrete (Type u))ᵒᵖ ⥤ Cat.{u,u}) ∧
    ¬ IsAccessibleCategory.{u} ((Discrete (Type u))ᵒᵖ ⥤ Cat.{u,u}) := by sorry
end OMA.S_mo_363176
