import Mathlib
/-! # Seeking for a counter-example for regularity properties of abelian categories
Source: https://mathoverflow.net/questions/332743

The category of abelian groups, presented as integer modules, is the example.
Local finite generation is expressed by saying every module is the supremum
of its finitely generated submodules. Failure of enough finitely generated
projectives means that some object is not a quotient of any such object.
-/
namespace OMA.S_mo_332743
 theorem main :
    CategoryTheory.IsGrothendieckAbelian.{0} (ModuleCat.{0} ℤ) ∧
    CategoryTheory.EnoughProjectives (ModuleCat.{0} ℤ) ∧
    (∀ M : ModuleCat.{0} ℤ, sSup {N : Submodule ℤ M | N.FG} = ⊤) ∧
    (∃ M : ModuleCat.{0} ℤ, ∀ P : ModuleCat.{0} ℤ,
      Module.Finite ℤ P → CategoryTheory.Projective P →
      ∀ f : P ⟶ M, ¬ CategoryTheory.Epi f) := by sorry
end OMA.S_mo_332743
