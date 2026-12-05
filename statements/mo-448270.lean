import Mathlib
/-! # Conditions for natural transformations of weights to induce adjunctions of weighted limits
https://mathoverflow.net/questions/448270

Work intrinsically in the bicategory containing the weights (in the application,
objects are Cat-valued diagrams, arrows are transformations and cells are modifications).
A sufficient condition uniform in X is that the map of weights have an adjoint
in that bicategory. Precomposition then has the opposite handedness.
-/
namespace OMA.S_mo_448270
open CategoryTheory Bicategory
universe w v u
theorem main : ∀ {B : Type u} [Bicategory.{w,v} B] {M W : B} (α : M ⟶ W) (β : W ⟶ M),
    Nonempty (Bicategory.Adjunction α β) → ∀ X : B,
    Nonempty (CategoryTheory.Adjunction (precomp X β) (precomp X α)) := by sorry
end OMA.S_mo_448270
