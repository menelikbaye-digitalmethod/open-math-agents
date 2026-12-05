import Mathlib

/-!
# Linear determinantal and quasideterminantal representations of polynomials

The first clause is scalar determinantal representation over the rationals.
The second linearizes a polynomial matrix over any coefficient ring using
a block pencil with zero upper-left block. A two-sided polynomial inverse
of the lower diagonal block gives the Schur complement used here as the
matrix-valued quasideterminant. The variable commutes with coefficients.

Source: https://mathoverflow.net/questions/385566
-/

open scoped Polynomial

universe u

namespace OMA.S_mo_385566

theorem main :
    (∀ (n : ℕ) (p : MvPolynomial (Fin n) ℚ),
      ∃ (m : ℕ) (L : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℚ)),
        (∀ i j, (L i j).totalDegree ≤ 1) ∧ L.det = p) ∧
    (∀ (R : Type u) [Ring R] (n : ℕ) (P : Matrix (Fin n) (Fin n) R[X]),
      ∃ (d : ℕ)
        (B : Matrix (Fin n) (Fin (d + 1) × Fin n) R[X])
        (C : Matrix (Fin (d + 1) × Fin n) (Fin n) R[X])
        (D E : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X]),
        (∀ i j, (B i j).natDegree ≤ 1) ∧
        (∀ i j, (C i j).natDegree ≤ 1) ∧
        (∀ i j, (D i j).natDegree ≤ 1) ∧
        D * E = 1 ∧ E * D = 1 ∧ -(B * E * C) = P) := by
  sorry

end OMA.S_mo_385566
