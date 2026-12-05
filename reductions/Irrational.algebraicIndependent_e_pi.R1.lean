import FormalConjectures.Wikipedia.Irrational

-- Reduction Irrational.algebraicIndependent_e_pi.R1 of step Irrational.algebraicIndependent_e_pi
-- Credit: @Oceanswave

/-!
# Normalized Integer Exponential-Polynomial Reduction for Algebraic Independence of `e` and `π`

Clears rational denominators from `MvPolynomial (Fin 2) ℚ` to `ℤ`, factors out common powers of
`e ≠ 0` and `π ≠ 0` so the reduced bivariate polynomial has nonzero terms on both axes
(`i = 0` and `j = 0`), discharges single-monomial relations, and rewrites `(Real.exp 1) ^ i` as
`Real.exp (i : ℝ)`.
-/

namespace OMA.R_Irrational_algebraicIndependent_e_pi_R1

open Finset

def H1 : Prop :=
  (∀ (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℤ),
    (∃ j : Fin (d + 1), c 0 j ≠ 0) →
    (∃ i : Fin (d + 1), c i 0 ≠ 0) →
    (∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ c i j ≠ 0) →
    (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) ≠ 0) →
  (AlgebraicIndependent ℚ ![Real.exp 1, Real.pi])

def H2 : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℤ),
    (∃ j : Fin (d + 1), c 0 j ≠ 0) →
    (∃ i : Fin (d + 1), c i 0 ≠ 0) →
    (∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ c i j ≠ 0) →
    (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ)) ≠ 0

theorem main : H1 → H2 → type_of% @Irrational.algebraicIndependent_e_pi :=
  fun h1 h2 => h1 h2

end OMA.R_Irrational_algebraicIndependent_e_pi_R1
