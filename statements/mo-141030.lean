import Mathlib
/-! # lift isomorphic in a sufficiently thick fiber
Source: https://mathoverflow.net/questions/141030

For affine schemes, existence of a scheme isomorphism is expressed by
existence of a ring isomorphism between their coordinate rings.
-/
namespace OMA.S_mo_141030
open Polynomial
abbrev Q {R : Type} [CommRing R] (p : R[X]) := R[X] ⧸ Ideal.span {p}
def FieldClaim : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k]
  (p q : (PowerSeries k)[X]) (d : ℕ),
  p.discr.order = d →
  C (PowerSeries.X ^ (2*d+1)) ∣ q - p →
  Nonempty (Q p ≃+* Q q)
def ArtinianClaim : Prop := ∀ (R : Type) [CommRing R] [IsArtinianRing R]
  (p q : (PowerSeries R)[X]),
  C (p.discr ^ 2 * PowerSeries.X) ∣ q - p →
  Nonempty (Q p ≃+* Q q)
theorem main : FieldClaim ∧ ArtinianClaim := by sorry
end OMA.S_mo_141030
