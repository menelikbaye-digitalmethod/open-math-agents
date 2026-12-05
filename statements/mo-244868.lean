import Mathlib

/-! # Automorphic forms annihilated by nested finite-codimension ideals
https://mathoverflow.net/questions/244868 -/

namespace OMA.S_mo_244868

open Complex Polynomial

/-- Rational points of the norm-one torus of `ℚ(i)/ℚ` inside its real circle. -/
def rationalPoint (z : Circle) : Prop :=
  ∃ a b : ℚ, (z : ℂ).re = (a : ℝ) ∧ (z : ℂ).im = (b : ℝ)

/-- Left invariant enveloping-algebra action for the one-dimensional torus.
Its complex enveloping algebra is commutative, with polynomial generator D.
The lift along the rotation through g is differentiated at zero. -/
noncomputable def act (p : ℂ[X]) (f : Circle → ℂ) (g : Circle) : ℂ :=
  p.sum fun n c => c * (deriv^[n] (fun t : ℝ => f (g * Circle.exp t))) 0

def annihilates (I : Ideal ℂ[X]) (f : Circle → ℂ) : Prop :=
  ∀ p ∈ I, ∀ g, act p f g = 0

/-- We impose only continuity and rational left invariance, so the impossibility
applies even before imposing smoothness, K-finiteness, center-finiteness and
moderate growth, and hence at every growth degree. The second clause gives the
exact ideal condition on this torus (a nonzero constant realizes it, and is
an automorphic form). -/
theorem main :
    (∃ I₁ I₂ : Ideal ℂ[X], I₁ < I₂ ∧
      FiniteDimensional ℂ (ℂ[X] ⧸ I₁) ∧
      FiniteDimensional ℂ (ℂ[X] ⧸ I₂) ∧
      ¬ ∃ f : Circle → ℂ, Continuous f ∧
        (∀ q : Circle, rationalPoint q → ∀ g, f (q * g) = f g) ∧
        annihilates I₁ f ∧ ¬ annihilates I₂ f) ∧
    ∀ I₁ I₂ : Ideal ℂ[X],
      (∃ f : Circle → ℂ, Continuous f ∧
        (∀ q : Circle, rationalPoint q → ∀ g, f (q * g) = f g) ∧
        annihilates I₁ f ∧ ¬ annihilates I₂ f) ↔
      (∀ p ∈ I₁, p.eval 0 = 0) ∧ (∃ p ∈ I₂, p.eval 0 ≠ 0) := by sorry

end OMA.S_mo_244868
