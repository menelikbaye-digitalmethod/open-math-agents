import Mathlib
/-! # A path between two maximal ideals of a commutative ring
https://mathoverflow.net/questions/379341

An algebraic certificate using the fixed test ring of continuous real functions
on the interval. Units detect disjoint zero sets, and `SubZeros` compares zero
sets using only the test ring operations.
-/
namespace OMA.S_mo_379341
abbrev A := C(unitInterval, ℝ)
def Apart (f g : A) : Prop := IsUnit (f*f + g*g)
def SubZeros (f g : A) : Prop := ∀ h, Apart g h → Apart f h

theorem main : ∀ (R : Type*) [CommRing R] (p q : PrimeSpectrum R),
  p.asIdeal.IsMaximal → q.asIdeal.IsMaximal →
  (Nonempty (Path p q) ↔ ∃ F : R → A,
    SubZeros 0 (F 0) ∧ Apart (F 1) 0 ∧
    (∀ a b, SubZeros (F a * F a + F b * F b) (F (a+b))) ∧
    (∀ a b, SubZeros (F (a*b)) (F a * F b) ∧ SubZeros (F a * F b) (F (a*b))) ∧
    (∀ a, F a 0 = 0 ↔ a ∈ p.asIdeal) ∧ (∀ a, F a 1 = 0 ↔ a ∈ q.asIdeal)) := by sorry
end OMA.S_mo_379341
