import Mathlib

/-! # What is the zero locus of a morphism of the derived category?
https://mathoverflow.net/questions/151027

Test closedness on affine schemes and maps of two-term strictly perfect
complexes `[R --d--> R]` and `[R --e--> R]`. The components of the map
are multiplication by `a,b` respectively. Derived base change is termwise
for these free complexes. Over the residue field a map is derived-zero iff
null-homotopic; a degree-lowering homotopy is a single scalar `h`.
-/
namespace OMA.S_mo_151027

def zeroLocus {R : Type} [CommRing R] (d e a b : R) : Set (PrimeSpectrum R) :=
  {p | ∃ h : p.asIdeal.ResidueField,
    algebraMap R p.asIdeal.ResidueField a = h * algebraMap R p.asIdeal.ResidueField d ∧
    algebraMap R p.asIdeal.ResidueField b = algebraMap R p.asIdeal.ResidueField e * h}

theorem main : ∀ (R : Type) [CommRing R] (d e a b : R), e*a = b*d →
    IsClosed (zeroLocus d e a b) := by sorry
end OMA.S_mo_151027
