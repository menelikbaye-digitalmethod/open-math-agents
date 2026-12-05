import Mathlib
/-! # (Affine) Schemes and the point of view of morphisms with values in a field
https://mathoverflow.net/questions/190931
-/
namespace OMA.S_mo_190931
universe u
/-- The universe-indexed disjoint union of the sets of field-valued points. -/
structure Point (A : Type u) [CommRing A] where
  K : Type u
  [field : Field K]
  map : A →+* K
variable {A : Type u} [CommRing A]
instance (x : Point A) : Field x.K := x.field
def commonSource (x y : Point A) : Prop := ∃ z : Point A, ∃ i : z.K →+* x.K, ∃ j : z.K →+* y.K, i.comp z.map = x.map ∧ j.comp z.map = y.map
def commonTarget (x y : Point A) : Prop := ∃ z : Point A, ∃ i : x.K →+* z.K, ∃ j : y.K →+* z.K, i.comp x.map = z.map ∧ j.comp y.map = z.map
def kernelSetoid (A : Type u) [CommRing A] : Setoid (Point A) := Setoid.ker (fun x => RingHom.ker x.map)
theorem main : (∀ x y : Point A, (commonSource x y ↔ RingHom.ker x.map = RingHom.ker y.map) ∧ (commonTarget x y ↔ RingHom.ker x.map = RingHom.ker y.map)) ∧ ∃ e : Quotient (kernelSetoid A) ≃ PrimeSpectrum A, ∀ x : Point A, (e (Quotient.mk _ x)).asIdeal = RingHom.ker x.map := by sorry
end OMA.S_mo_190931
