import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Non-flat base change

Source: https://mathoverflow.net/questions/412142

For every Noetherian commutative local ring `R`, every injective hull `E` of its residue
field `k`, and every finitely generated `R`-module `M`, ask for a commutative `k`-algebra `S`
that is non-flat over `R` and for which the displayed Tor comparison holds in every
nonnegative degree as an isomorphism of `S`-modules. Composing with `k ≃+* F`
identifies the field factorization in the question with a map from `k` to `S`.
The injective hull condition uses an essential embedding of `k` into `E`.
Tor is computed by resolving `M`. On the right, the tensor functor takes values in
`S`-modules by the identification `(S ⊗[R] X) ⊗[S] (S ⊗[R] N) ≅ X ⊗[R] (S ⊗[R] N)`,
where `N` is the direct sum of the Matlis dual and `E`.
-/

namespace OMA.S_mo_412142

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct ChangeOfRings

universe u

/-- An injective module containing the residue field as an essential submodule. -/
def IsResidueFieldHull (R : Type u) [CommRing R] [IsLocalRing R]
    (E : ModuleCat.{u} R) : Prop :=
  Module.Injective R E ∧
    ∃ i : IsLocalRing.ResidueField R →ₗ[R] E, Function.Injective i ∧
      ∀ x : E, x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ LinearMap.range i

/-- Extension of scalars followed by tensoring over the target ring. -/
noncomputable def baseChangedTensor {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (N : ModuleCat.{u} R) : ModuleCat.{u} R ⥤ ModuleCat.{u} S :=
  ModuleCat.extendScalars f ⋙ tensorRight ((ModuleCat.extendScalars f).obj N)

instance {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars f).Additive where
  map_add {X Y} g h := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (ModuleCat.extendScalars f).map (g + h) ((1 : S) ⊗ₜ[R,f] x) =
      (ModuleCat.extendScalars f).map g ((1 : S) ⊗ₜ[R,f] x) +
        (ModuleCat.extendScalars f).map h ((1 : S) ⊗ₜ[R,f] x)
    simp only [ModuleCat.ExtendScalars.map_tmul]
    change (1 : S) ⊗ₜ[R,f] (g x + h x) = _
    let : Module R S := Module.compHom S f
    exact TensorProduct.tmul_add _ _ _

instance {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (N : ModuleCat.{u} R) :
    (baseChangedTensor f N).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

/-- The coefficient module `Mᵛ ⊕ E`. -/
abbrev coefficients {R : Type u} [CommRing R] (M E : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R ((M →ₗ[R] E) × E)

theorem main :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      (M E : ModuleCat.{u} R) [Module.Finite R M],
      IsResidueFieldHull R E →
      ∃ (S : Type u) (_ : CommRing S) (g : IsLocalRing.ResidueField R →+* S),
        let f := g.comp (IsLocalRing.residue R)
        ¬ Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) ∧
        ∀ n : ℕ, Nonempty (
          (ModuleCat.extendScalars f).obj (((Tor' (ModuleCat.{u} R) n).obj M).obj
            (coefficients M E)) ≅
          ((baseChangedTensor f (coefficients M E)).leftDerived n).obj M) := by sorry

end OMA.S_mo_412142
