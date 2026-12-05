import Mathlib

/-!
# Can a finite group have its third cohomology determined by a quotient group?

Source: https://mathoverflow.net/questions/240468
Credit: @harryxo

The second existence question asks for a finite group with a nonidentity outer
automorphism acting trivially on its third cohomology with coefficients in U(1).

Formalization notes:
* Groups are written additively. The condition on the automorphism states that its
  class in the quotient of the automorphism group by the inner automorphisms is nonidentity.
* U(1) is written additively as the circle group ℝ/ℤ, with trivial action by the finite group.
* The operators below are the inhomogeneous cochain differentials in degrees two
  and three. Each three-cocycle is tested directly. The difference between its
  pullback by the automorphism and itself must be a coboundary, which is precisely
  equality of the two cohomology classes.
* A disproof would rule out every finite group with such an automorphism.
-/

namespace OMA.S_mo_240468

/-- The inhomogeneous differential on two-cochains for trivial coefficients. -/
def differentialTwo {G A : Type*} [AddGroup G] [AddCommGroup A] (f : G → G → A)
    (a b c : G) : A :=
  f b c - f (a + b) c + f a (b + c) - f a b

/-- The inhomogeneous differential on three-cochains for trivial coefficients. -/
def differentialThree {G A : Type*} [AddGroup G] [AddCommGroup A] (f : G → G → G → A)
    (a b c d : G) : A :=
  f b c d - f (a + b) c d + f a (b + c) d - f a b (c + d) + f a b c

theorem main :
    ∃ (G : Type) (group : AddGroup G),
      letI := group
      Finite G ∧ ∃ σ : G ≃+ G,
        (¬ ∃ z : G, ∀ x, σ x = z + x - z) ∧
        ∀ f : G → G → G → AddCircle (1 : ℝ),
          (∀ a b c d, differentialThree f a b c d = 0) →
          ∃ g : G → G → AddCircle (1 : ℝ),
            ∀ a b c, f (σ a) (σ b) (σ c) - f a b c = differentialTwo g a b c := by
  sorry

end OMA.S_mo_240468
