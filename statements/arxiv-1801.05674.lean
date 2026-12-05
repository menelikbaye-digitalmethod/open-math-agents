import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Finiteness.Defs

open CategoryTheory

namespace OMA.S_arxiv_1801_05674

-- arXiv:1801.05674. An Artin algebra is a finite algebra over a commutative Artinian ring.
-- The abstract conjectures that the injective dimension of its Jacobson radical equals its
-- left global dimension.
def IsArtinAlgebra (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  IsArtinianRing R ∧ Module.Finite R A

noncomputable def leftGlobalDimension (A : Type) [Ring A] : WithBot ℕ∞ :=
  ⨆ M : ModuleCat.{0} A, projectiveDimension M

theorem main :
    ∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A],
      IsArtinAlgebra R A →
        injectiveDimension (ModuleCat.of A (↥(Ring.jacobson A))) = leftGlobalDimension A := by
  sorry

end OMA.S_arxiv_1801_05674
