import Mathlib

/-! # Simple description of a Grothendieck topology on the opposite of f.p. complex algebras
Source: https://mathoverflow.net/questions/333346
-/
namespace OMA.S_mo_333346
open CategoryTheory

abbrev fp : ObjectProperty (CommAlgCat.{0} ℂ) := fun A => Algebra.FinitePresentation ℂ A
abbrev Site := fp.FullSubcategoryᵒᵖ
abbrev Local (L : Site) : Prop := IsLocalRing L.unop.obj

def Admissible (K : GrothendieckTopology Site) : Prop :=
  K.Subcanonical ∧ ∀ (L : Site), Local L → ∀ S : Sieve L, S ∈ K L → S = ⊤

theorem main : ∃ J : GrothendieckTopology Site,
    IsGreatest {K | Admissible K} J ∧ ∀ (X : Site) (S : Sieve X),
      S ∈ J X ↔ S ∈ Sheaf.canonicalTopology Site X ∧
        ∀ (L : Site), Local L → ∀ f : L ⟶ X, S.arrows f := by sorry

end OMA.S_mo_333346
