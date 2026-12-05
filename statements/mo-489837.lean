import Mathlib
/-! # The derived completion of a ring is a ring
https://mathoverflow.net/questions/489837
-/
namespace OMA.S_mo_489837
universe u
/-- The telescope criterion for a module in degree zero: the difference operator
on sequences for each element of the ideal is bijective. -/
def DerivedComplete {A : Type u} [CommRing A] (I : Ideal A) (N : Type u)
    [AddCommGroup N] [Module A N] : Prop :=
  ∀ a ∈ I, Function.Bijective (fun v : ℕ → N => fun n => v n - a • v (n+1))
/-- The module reflection characterization of the degree-zero derived completion. -/
def IsDerivedCompletion {A : Type u} [CommRing A] (I : Ideal A) (X : Type u)
    [AddCommGroup X] [Module A X] (η : A →ₗ[A] X) : Prop :=
  DerivedComplete I X ∧ ∀ (N : Type u) [AddCommGroup N] [Module A N], DerivedComplete I N →
    ∀ g : A →ₗ[A] N, ∃! f : X →ₗ[A] N, f.comp η = g
/-- An associative commutative bilinear multiplication with unit the image of one
is a commutative unital ring law on the given additive group. -/
theorem main : ∀ {A : Type u} [CommRing A] (I : Ideal A), I.FG →
    ∀ (X : Type u) [AddCommGroup X] [Module A X] (η : A →ₗ[A] X),
    IsDerivedCompletion I X η → ∃ m : X →ₗ[A] X →ₗ[A] X,
      (∀ x, m (η 1) x = x) ∧ (∀ x y, m x y = m y x) ∧
      (∀ x y z, m (m x y) z = m x (m y z)) := by sorry
end OMA.S_mo_489837
