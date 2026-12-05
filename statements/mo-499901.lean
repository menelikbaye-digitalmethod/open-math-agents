import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# When does an `FG`-module have a projective `R`-form?

Source: https://mathoverflow.net/questions/499901

For a splitting `p`-modular system and a finite-dimensional `FG`-module `V`, the
question asks for a module-theoretic criterion for a projective `R`-form.
A projective form is a finitely generated projective `RG`-submodule of `V`
whose localization at the nonzero elements of `R` is `V`. The inclusion
identifies this localization with extension of scalars to `F`, with the induced
`G`-action.

The proposed criterion is an integral orbit frame in `V`. Choose finitely many
vectors `vᵢ` and `F`-linear functionals `φᵢ`. All the scalars `φᵢ(g • vⱼ)`
must belong to the image of `R` in `F`, and the translates of the frame must
reconstruct each vector `x` by the formula
`∑ i, ∑ g, φᵢ(g⁻¹ • x) • (g • vᵢ) = x`.
-/

namespace OMA.S_mo_499901

open nonZeroDivisors
open scoped BigOperators

universe u v w z

/-- A field splits the group algebra if all endomorphisms of each simple module are scalars. -/
def SplitsGroupAlgebra (K : Type u) (G : Type v) [Field K] [Group G] : Prop :=
  ∀ (W : Type (max u v)) [AddCommGroup W] [Module (MonoidAlgebra K G) W]
    [IsSimpleModule (MonoidAlgebra K G) W],
    ∀ f : W →ₗ[MonoidAlgebra K G] W,
      ∃ c : K, ∀ w : W, f w = (algebraMap K (MonoidAlgebra K G) c) • w

noncomputable section

variable (R F G V : Type*) [CommRing R] [Field F] [Algebra R F] [Group G]
  [AddCommGroup V] [Module R V] [Module F V] [Module (MonoidAlgebra F G) V]
  [IsScalarTower R F V] [IsScalarTower F (MonoidAlgebra F G) V]

/-- Restrict the `FG`-action along the coefficient map from `RG`. -/
abbrev restrictedGroupModule : Module (MonoidAlgebra R G) V :=
  Module.compHom V (MonoidAlgebra.mapRingHom G (algebraMap R F))

/-- The restricted group algebra action is compatible with the coefficient ring action. -/
abbrev restrictedGroupTower :
    letI := restrictedGroupModule R F G V
    IsScalarTower R (MonoidAlgebra R G) V := by
  let := restrictedGroupModule R F G V
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change MonoidAlgebra.mapRingHom G (algebraMap R F)
    (algebraMap R (MonoidAlgebra R G) r) • x = r • x
  rw [show MonoidAlgebra.mapRingHom G (algebraMap R F)
      (algebraMap R (MonoidAlgebra R G) r) =
      algebraMap F (MonoidAlgebra F G) (algebraMap R F r) from
    DFunLike.congr_fun (MonoidAlgebra.mapRingHom_comp_algebraMap (M := G)
      (algebraMap R F)) r, algebraMap_smul, algebraMap_smul]

/-- A projective `R`-form realized as a lattice in the given representation. -/
def HasProjectiveForm : Prop :=
  letI := restrictedGroupModule R F G V
  letI := restrictedGroupTower R F G V
  ∃ L : Submodule (MonoidAlgebra R G) V,
    Module.Finite (MonoidAlgebra R G) L ∧ Module.Projective (MonoidAlgebra R G) L ∧
      IsLocalizedModule R⁰ (L.subtype.restrictScalars R)

/-- An orbit frame specified entirely by vectors, functional values, and the action on `V`. -/
def HasIntegralOrbitFrame [Fintype G] : Prop :=
  ∃ (n : ℕ) (v : Fin n → V) (φ : Fin n → V →ₗ[F] F),
    (∀ i j g, φ i (MonoidAlgebra.of F G g • v j) ∈ Set.range (algebraMap R F)) ∧
    ∀ x : V, (∑ i, ∑ g : G, φ i (MonoidAlgebra.of F G g⁻¹ • x) •
      (MonoidAlgebra.of F G g • v i)) = x

end

theorem main :
    ∀ (p : ℕ) (R : Type u) (F : Type v) (G : Type w) (V : Type z)
      [CommRing R] [IsDomain R] [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
      [Group G] [Fintype G] [AddCommGroup V] [Module R V] [Module F V]
      [Module (MonoidAlgebra F G) V] [IsScalarTower R F V]
      [IsScalarTower F (MonoidAlgebra F G) V] [Module.Finite F V]
      (hDVR : IsDiscreteValuationRing R),
      letI := hDVR
      ∀ [CharP (IsLocalRing.ResidueField R) p], Nat.Prime p → SplitsGroupAlgebra F G → SplitsGroupAlgebra (IsLocalRing.ResidueField R) G →
      (HasProjectiveForm R F G V ↔ HasIntegralOrbitFrame R F G V) := by sorry

end OMA.S_mo_499901
