import Mathlib

/-!
# Smooth Cartier extensions in projective three-space

MathOverflow 420634, Extending effective Cartier divisors, smooth case.
https://mathoverflow.net/questions/420634

Take the coordinate planes D₁ = V(x) and D₂ = V(y) in complex projective
three-space and the line C = V(x,z) in D₁. In homogeneous coordinates a Cartier
divisor is cut out by a nonzero homogeneous polynomial. The proposed smooth
divisor must contain C, avoid D₂ away from D₁, and meet D₁ in codimension two.
The latter condition is equivalent here to failing to contain D₁.
-/

namespace OMA.S_mo_420634

noncomputable def value (f : MvPolynomial (Fin 4) ℂ) (x y z t : ℂ) : ℂ :=
  MvPolynomial.eval ![x, y, z, t] f

def smooth (f : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ p : Fin 4 → ℂ, p ≠ 0 → MvPolynomial.eval p f = 0 →
    ∃ i : Fin 4,
      deriv (fun s : ℂ => MvPolynomial.eval (p + s • Pi.single i 1) f) 0 ≠ 0

theorem main :
    ∃ (d : ℕ) (f : MvPolynomial (Fin 4) ℂ), 0 < d ∧ f.IsHomogeneous d ∧
      (∀ y t : ℂ, value f 0 y 0 t = 0) ∧
      (∀ x z t : ℂ, x ≠ 0 → value f x 0 z t ≠ 0) ∧
      (∃ y z t : ℂ, value f 0 y z t ≠ 0) ∧ smooth f := by
  sorry

end OMA.S_mo_420634
