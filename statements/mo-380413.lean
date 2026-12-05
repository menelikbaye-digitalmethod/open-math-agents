import Mathlib

/-!
# MathOverflow 380413

Source: https://mathoverflow.net/questions/380413

Working in characteristic zero, consider a sequence of flat families of
singularities `fᵢ : Xᵢ → Spec Rᵢ` over DVRs, such that the generic fibre
of `fᵢ` is isomorphic to the special fibre of `fᵢ₊₁`. The question is
whether the families eventually become equisingular: that is, whether
for all sufficiently large `i` there is a resolution of singularities
`Y → Xᵢ` such that `(Y, E) → Spec Rᵢ` is smooth on every stratum of the
union `E` of the exceptional divisors.

Comments discuss the isolated case and versal deformation spaces, but
do not settle the question. This formalizes the original (not
necessarily isolated) statement.

A resolution is a proper birational morphism from a scheme that is
smooth over `Spec ℚ`. The exceptional locus is the set of points at
which the morphism is not a local isomorphism. A stratum of that locus
is the intersection of some of its irreducible components, minus the
others. Smoothness on a stratum means the stratum can be realized as a
locally closed subscheme whose structure morphism to the DVR is smooth.
-/

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace OMA.S_mo_380413

variable {X Y : Scheme}

/-- `π` is a local isomorphism at `y` if it restricts to an isomorphism
between open neighbourhoods of `y` and of `π y`. -/
def IsLocalIsoAt (π : Y ⟶ X) (y : Y) : Prop :=
  ∃ (U : Y.Opens) (V : X.Opens) (e : U.toScheme ≅ V.toScheme),
    y ∈ U ∧ π.base y ∈ V ∧ U.ι ≫ π = e.hom ≫ V.ι

/-- The exceptional locus of a morphism: the points at which it is not
a local isomorphism. -/
def exceptionalLocus (π : Y ⟶ X) : Set Y := {y : Y | ¬ IsLocalIsoAt π y}

/-- Irreducible components of a subset `Z ⊆ Y`, viewed as subsets of `Y`. -/
def componentsIn (Z : Set Y) : Set (Set Y) :=
  {C | ∃ (C' : Set Z), C' ∈ irreducibleComponents (X := Z) ∧ C = Subtype.val '' C'}

/-- A stratum of a closed set: the intersection of a nonempty family of
irreducible components, minus the remaining components. -/
def stratum (Z : Set Y) (S : Set (Set Y)) : Set Y :=
  (⋂₀ S) \ ⋃₀ (componentsIn Z \ S)

/-- A scheme in characteristic zero that is smooth over `Spec ℚ`. -/
def IsSmoothOverQ (Y : Scheme) : Prop :=
  ∃ (s : Y ⟶ Spec (CommRingCat.of ℚ)), Smooth s

/-- A proper birational morphism from a smooth characteristic-zero
source, used here as a resolution of singularities. -/
def IsResolution (π : Y ⟶ X) : Prop :=
  IsProper π ∧ Scheme.Birational Y X ∧ IsSmoothOverQ Y

/-- The special fibre of a family over a DVR, i.e. the fibre over the
closed point of `Spec R`. -/
noncomputable def specialFiber (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of R)) : Scheme :=
  f.fiber (closedPoint (CommRingCat.of R))

/-- The generic fibre of a family over a DVR, i.e. the fibre over the
generic point of `Spec R`. -/
noncomputable def genericFiber (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of R)) : Scheme :=
  f.fiber (genericPoint (Spec (CommRingCat.of R)))

/-- A family over a DVR is equisingular if it admits a resolution of
singularities that is smooth over the base on every stratum of the
exceptional locus. -/
def IsEquisingular (R : Type) [CommRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (Y : Scheme) (π : Y ⟶ X),
    IsResolution π ∧
      ∀ (S : Set (Set Y)),
        S ⊆ componentsIn (exceptionalLocus π) → S.Nonempty →
          (stratum (exceptionalLocus π) S).Nonempty →
            ∃ (W : Scheme) (i : W ⟶ Y),
              IsImmersion i ∧
                Set.range i.base = stratum (exceptionalLocus π) S ∧
                  Smooth (i ≫ π ≫ f)

/-- In characteristic zero, does every sequence of flat finite-type
families of singularities over DVRs, with the generic fibre of each
family isomorphic to the special fibre of the next, eventually become
equisingular? -/
theorem main :
    ∀ (R : ℕ → Type) (X : ℕ → Scheme)
      [∀ n, CommRing (R n)] [∀ n, IsDomain (R n)]
      [∀ n, IsDiscreteValuationRing (R n)] [∀ n, CharZero (R n)]
      (f : ∀ n, X n ⟶ Spec (CommRingCat.of (R n))),
      (∀ n, Flat (f n) ∧ LocallyOfFiniteType (f n)) →
        (∀ n, Nonempty
          (genericFiber (R n) (f n) ≅ specialFiber (R n.succ) (f n.succ))) →
          ∃ (N : ℕ), ∀ n, N ≤ n → IsEquisingular (R n) (f n) := by
  sorry

end OMA.S_mo_380413
