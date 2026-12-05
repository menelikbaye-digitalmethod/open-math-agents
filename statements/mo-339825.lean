import Mathlib

/-!
# Test rational singularities after forming invariants

Source: https://mathoverflow.net/questions/339825 (Question Machine, 4 September 2019)
Credit: @sobrien032

Question (MathOverflow 339825, Question Machine, 4 September 2019).
"Let $R$ be a normal local domain of dimension $2$ and odd residue characteristic endowed with
the action of the finite group $G \cong \mathbb{Z}/2\mathbb{Z}$. Suppose that the ring of
invariants $R^G$ has rational singularities. Does this mean that $R$ also have rational
singularities?"

`main` states the affirmative answer.

Conventions and definitions:
* A normal local domain of dimension 2 is formalized as a Noetherian integrally closed local
  integral domain `R : Type` (`CommRing R`, `IsDomain R`, `IsNoetherianRing R`, `IsLocalRing R`,
  `IsIntegrallyClosed R`) satisfying `ringKrullDim R = 2`.
* Odd residue characteristic is formalized as `Odd (ringChar (IsLocalRing.ResidueField R))`,
  which holds precisely when the residue field has odd prime characteristic (matching the
  asker's remark "I am not really interested in $R$ of residue characteristic $0$").
* The action of `G ≅ ℤ/2ℤ` on `R` is formalized by a group `G : Type` with
  `Nonempty (G ≃* Multiplicative (ZMod 2))` and `MulSemiringAction G R`, and the ring of
  invariants `R^G` is Mathlib's `FixedPoints.subring R G`.
* A scheme `X : AlgebraicGeometry.Scheme.{0}` is regular (`IsRegularScheme X`) if it is locally
  Noetherian and every stalk `X.presheaf.stalk x` is a regular local ring (`IsRegularLocalRing`).
* `H1StructureSheaf X` is the first Zariski sheaf cohomology group `H^1(X, O_X)`, defined via
  Mathlib's `CategoryTheory.Sheaf.H` applied to the structure sheaf `X.sheaf` regarded as a sheaf
  of abelian groups on `(Opens X, Opens.grothendieckTopology X)`.
* `HasRationalSingularity R` states the standard definition of a rational surface singularity:
  there exists a desingularization `f : X ⟶ Spec R` (a proper birational morphism
  `AlgebraicGeometry.IsProper f` and `AlgebraicGeometry.Scheme.BirationalOver f (𝟙 _)` from a
  regular scheme `X`) such that `H^1(X, O_X) = 0` (`Subsingleton (H1StructureSheaf X)`).
  The question's context paragraph recalls "some (equivalently, any) desingularization
  $X \to \mathrm{Spec}(R)$ with $X$ regular obtained by successively blowing up closed points";
  using general proper birational desingularizations is the standard mathematical definition and
  avoids the technicality that non-rational surface singularities (including the counterexample
  in the comments) require normalizing between point blowups rather than blowing up reduced
  closed points alone.
* Dropped: the informal remarks mentioning more general finite groups of invertible order,
  residue characteristic 0, and whether additional hypotheses might force a positive answer, as
  these are side comments rather than part of the main yes/no question.
-/

namespace OMA.S_mo_339825

/-- The forgetful functor from commutative rings to abelian groups. -/
def commRingToAddCommGrp : CategoryTheory.Functor CommRingCat.{0} AddCommGrpCat.{0} where
  obj R := AddCommGrpCat.of R
  map f := AddCommGrpCat.ofHom f.hom.toAddMonoidHom

/-- The structure sheaf of a scheme regarded as a sheaf of abelian groups on the Zariski site. -/
noncomputable def structureSheafAb (X : AlgebraicGeometry.Scheme.{0}) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  ⟨CategoryTheory.Functor.comp X.presheaf commRingToAddCommGrp, by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp (Opens.grothendieckTopology X)
      (CategoryTheory.Functor.comp X.presheaf commRingToAddCommGrp)
      (CategoryTheory.forget AddCommGrpCat.{0})]
    exact (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp (Opens.grothendieckTopology X)
      X.presheaf (CategoryTheory.forget CommRingCat.{0})).mp X.sheaf.2⟩

/-- The first Zariski sheaf cohomology group `H^1(X, O_X)` of a scheme `X`. -/
noncomputable abbrev H1StructureSheaf (X : AlgebraicGeometry.Scheme.{0}) : Type 0 :=
  haveI : CategoryTheory.IsGrothendieckAbelian.{0}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  CategoryTheory.Sheaf.H (structureSheafAb X) 1

/-- A scheme is regular if it is locally Noetherian and every stalk is a regular local ring. -/
def IsRegularScheme (X : AlgebraicGeometry.Scheme.{0}) : Prop :=
  AlgebraicGeometry.IsLocallyNoetherian X ∧
    ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- A commutative ring `R` has a rational singularity if `Spec R` admits a desingularization
`f : X ⟶ Spec R` (proper and birational with `X` regular) satisfying `H^1(X, O_X) = 0`. -/
def HasRationalSingularity (R : Type) [CommRing R] : Prop :=
  ∃ (X : AlgebraicGeometry.Scheme.{0})
    (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of R)),
    AlgebraicGeometry.IsProper f ∧
    AlgebraicGeometry.Scheme.BirationalOver f
      (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (CommRingCat.of R))) ∧
    IsRegularScheme X ∧
    Subsingleton (H1StructureSheaf X)

/-- If `R` is a normal Noetherian local domain of Krull dimension 2 and odd residue
characteristic with an action of `G ≅ ℤ/2ℤ` whose invariant ring `R^G` has rational
singularities, then `R` also has rational singularities. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
      [IsIntegrallyClosed R],
      ringKrullDim R = 2 →
      Odd (ringChar (IsLocalRing.ResidueField R)) →
      ∀ (G : Type) [Group G] [MulSemiringAction G R],
        Nonempty (G ≃* Multiplicative (ZMod 2)) →
        HasRationalSingularity (FixedPoints.subring R G) →
        HasRationalSingularity R := by
  sorry

end OMA.S_mo_339825
