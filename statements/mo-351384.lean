import Mathlib
/-! # Characterization of geometric morphisms without referring explicitly to the left adjoint?
https://mathoverflow.net/questions/351384

Abelian-category version. For a left adjoint of abelian categories (automatically additive and right exact), exactness is equivalently preservation of monomorphisms. Grothendieck abelian categories have enough injectives. -/
namespace OMA.S_mo_351384
open CategoryTheory
universe u v
theorem main : ∀ {E F : Type u} [Category.{v} E] [Category.{v} F] [Abelian E] [Abelian F] [EnoughInjectives E] (G : E ⥤ F) [G.IsRightAdjoint], (∃ (L : F ⥤ E) (_ : L ⊣ G), L.PreservesMonomorphisms) ↔ ∀ (I : E) [Injective I], Injective (G.obj I) := by sorry
end OMA.S_mo_351384
