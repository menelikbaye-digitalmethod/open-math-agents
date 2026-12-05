import Mathlib
/-! # Is the property of being a quasi-affine morphism checkable on closed points?
https://mathoverflow.net/questions/350015

Affine-chart presentation of the doubled affine line over the ordinary affine line.
For a commutative ring R and t in R, glue two copies of Spec R by the identity
on D(t). A global section of O is a pair (a,b) agreeing in R[1/t].
For the trivial line bundle all positive tensor powers are again trivial.
The ample-section basis criterion is that the two standard charts admit a
refinement by nonvanishing loci of such sections. Indeed each such locus
contained in a chart is principal there, hence affine, and such affine loci
covering the scheme suffice by the affine-open covering criterion for ampleness.
The charts are interchangeable, so it suffices to test the first chart. Containment
in the first chart says that the second component vanishes at every prime outside D(t).
-/
namespace OMA.S_mo_350015

def AmpleOnDouble (R : Type*) [CommRing R] (t : R) : Prop :=
  ∀ P : PrimeSpectrum R, ∃ a b : R,
    algebraMap R (Localization.Away t) a = algebraMap R (Localization.Away t) b ∧
    a ∉ P.asIdeal ∧ ∀ Q : PrimeSpectrum R, t ∈ Q.asIdeal → b ∈ Q.asIdeal

/-- The projection of the doubled line (gluing at D(X)) to the affine line
is finite type. On the closed fiber X=c the two charts and gluing parameter
base-change to ℂ and c. Since the base is affine, relative ampleness here
is ampleness on the total space. This counterexample uses L=O, so also
answers the quasi-affine version. -/
theorem main : (∀ c : ℂ, AmpleOnDouble ℂ c) ∧
    ¬ AmpleOnDouble (Polynomial ℂ) Polynomial.X := by sorry
end OMA.S_mo_350015
