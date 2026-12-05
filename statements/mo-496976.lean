import Mathlib
/-! # Functions which are singular on intersections of divisors
https://mathoverflow.net/questions/496976

Use the additive quotient in the two-divisor Čech complex. Stalkwise, R is
the local ring, x and y the equations, and A the algebra obtained by adjoining
the two reciprocals. The class vanishes off the common zero locus. In the
coordinate Laurent polynomial model the single-pole subspaces are spanned
by the two half-planes of exponents.
-/
namespace OMA.S_mo_496976

noncomputable def pole (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (i : A) := Algebra.adjoin R ({i} : Set A)

noncomputable def mixed {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (i j : A) := ((pole R i).toSubmodule ⊔ (pole R j).toSubmodule).mkQ

abbrev L := (ℤ × ℤ) →₀ ℂ

def half (p : ℤ × ℤ → Prop) : Submodule ℂ L where
  carrier := {f | ∀ i, ¬ p i → f i = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg i hi; simp [hf i hi, hg i hi]
  smul_mem' := by intro c f hf i hi; simp [hf i hi]

noncomputable def coordClass := ((half (fun i => 0 ≤ i.2)) ⊔ (half (fun i => 0 ≤ i.1))).mkQ

theorem main :
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
      (x y : R) (i j : A), algebraMap R A x * i = 1 → algebraMap R A y * j = 1 →
      pole R i ⊔ pole R j = ⊤ →
      (∀ f, mixed (R := R) i j f = 0 ↔ ∃ u ∈ pole R i, ∃ v ∈ pole R j, u + v = f) ∧
      ((IsUnit x ∨ IsUnit y) → ∀ f, mixed (R := R) i j f = 0)) ∧
    coordClass (Finsupp.single (-1,-1) 1) ≠ 0 ∧
    coordClass (Finsupp.single (-1,0) 1 + Finsupp.single (0,-1) 1) = 0 := by sorry
end OMA.S_mo_496976
