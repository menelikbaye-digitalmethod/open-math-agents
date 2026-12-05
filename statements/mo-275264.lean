import Mathlib

/-! # Monodromy and simple system of local coefficients
https://mathoverflow.net/questions/275264

A cohomology local system is modeled degreewise by its transport functor.
On a path component, simplicity means isomorphism to the constant system
with value the cohomology of the fibre at the basepoint. -/

open CategoryTheory

namespace OMA.S_mo_275264

theorem main :
    ∀ (B : Type) [TopologicalSpace B] (b : FundamentalGroupoid B)
      (L : FundamentalGroupoid B ⥤ ModuleCat ℚ),
      (∀ x : FundamentalGroupoid B, Nonempty (b ⟶ x)) →
      ((∀ p : b ⟶ b, L.map p = 𝟙 (L.obj b)) ↔
        Nonempty (L ≅ (Functor.const (FundamentalGroupoid B)).obj (L.obj b))) := by sorry

end OMA.S_mo_275264
