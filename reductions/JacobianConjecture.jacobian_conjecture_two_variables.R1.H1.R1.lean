import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1

-- Reduction JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1 of step JacobianConjecture.jacobian_conjecture_two_variables.R1.H1
-- Credit: @Oceanswave

/-!
# Origin-Fixing and Unit-Jacobian Normalization for the 2D Jacobian Conjecture

Any two-variable regular function `F` over a characteristic-zero field `k` with nonzero
constant Jacobian determinant `F.Jacobian.det = .C c` (`c ≠ 0`) can be post-composed with
the invertible affine map `(x, y) ↦ (c⁻¹ * (x - F₀(0, 0)), y - F₁(0, 0))` to obtain a
regular function `F₀` fixing the origin (`∀ i, constantCoeff (F₀ i) = 0`) with
`F₀.Jacobian.det = 1`, transferring any polynomial inverse of `F₀` directly back to `F`.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1

open MvPolynomial RegularFunction

def H1 : Prop :=
  (∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∀ i : Fin 2, MvPolynomial.constantCoeff (F i) = 0) →
    F.Jacobian.det = 1 →
      ∃ (G : RegularFunction k (Fin 2) (Fin 2)),
        G.comp F = id k (Fin 2) ∧ F.comp G = id k (Fin 2)) →
  (∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∃ c : k, c ≠ 0 ∧ F.Jacobian.det = .C c) →
      ∃ (G : RegularFunction k (Fin 2) (Fin 2)),
        G.comp F = id k (Fin 2) ∧ F.comp G = id k (Fin 2))

def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∀ i : Fin 2, MvPolynomial.constantCoeff (F i) = 0) →
    F.Jacobian.det = 1 →
      ∃ (G : RegularFunction k (Fin 2) (Fin 2)),
        G.comp F = id k (Fin 2) ∧ F.comp G = id k (Fin 2)

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1
