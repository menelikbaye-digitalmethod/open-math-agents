import Mathlib

/-!
# Modules with special properties

Source: https://mathoverflow.net/questions/422230
Credit: @harryxo

Mare asks for a characterization of indecomposable right modules whose nilpotent
endomorphisms all annihilate the socle, and for a way to test this property in QPA.
The answer by Øyvind Solberg proposes evaluating a basis of the Jacobson radical
of the endomorphism algebra on a basis of the socle.

`main` states that the proposed basis test is equivalent to the stated property.
A disproof would exhibit an indecomposable module for which the two tests disagree.

Formalization notes
* Modules are finite-dimensional over the base field, as in the QPA setting and
  the finite-length indecomposable modules considered in Dickson's cited paper.
* A right `A`-module is a left module over `Aᵐᵒᵖ`. The scalar tower gives the
  compatible base-field action. Indecomposability means the module is nonzero and
  in every complementary pair of submodules at least one is zero.
* The socle is the supremum of the simple submodules. The test takes arbitrary
  finite bases over the base field for the radical and the socle.
-/

namespace OMA.S_mo_422230

open scoped RingTheory

/-- The sum of all simple submodules. -/
def moduleSocle (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Submodule R M :=
  sSup {S : Submodule R M | IsAtom S}

theorem main : ∀ (K A M : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    [SMulCommClass Aᵐᵒᵖ K M] [FiniteDimensional K M] [Nontrivial M]
    (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (r s : ℕ)
    (radicalBasis : Module.Basis (Fin r) K
      ((Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K))
    (socleBasis : Module.Basis (Fin s) K ((moduleSocle Aᵐᵒᵖ M).restrictScalars K)),
    (∀ f : Module.End Aᵐᵒᵖ M, IsNilpotent f → moduleSocle Aᵐᵒᵖ M ≤ LinearMap.ker f) ↔
      ∀ i j, (radicalBasis i : Module.End Aᵐᵒᵖ M) (socleBasis j : M) = 0 := by
  sorry

end OMA.S_mo_422230
