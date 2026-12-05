import Mathlib

/-!
# Integral Bruhat factorisations of 2 x 2 matrices

Source: https://mathoverflow.net/questions/498193
Credit: @t1c1

For a principal ideal domain R, the question asks which M in GL_n(R) can be written as
M = U1 P U2 with U1, U2 upper triangular in GL_n(R) and P a permutation matrix (Question 1:
a classification). `main` answers the special case n = 2: such a factorisation exists exactly
when the lower left entry of M is zero or a unit of R. Upper triangular means every entry
strictly below the diagonal is zero; membership in GL_n(R) is `IsUnit` in the matrix ring;
permutation matrices are `Equiv.Perm.permMatrix`. Indices are 0 and 1, so M 1 0 is lower left.
-/

namespace OMA.S_mo_498193

/-- `U` is an upper triangular matrix in `GL_n(R)`: every entry strictly below the diagonal is
zero and `U` is invertible in the matrix ring over `R`. -/
def IsUpperUnit {R : Type} [CommRing R] {n : ℕ} (U : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, j < i → U i j = 0) ∧ IsUnit U

/-- `M` has an integral Bruhat factorisation: `M = U1 * P * U2` with `U1`, `U2` upper
triangular in `GL_n(R)` and `P` the permutation matrix of some permutation. -/
def HasIntegralBruhat {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ U1 U2 : Matrix (Fin n) (Fin n) R, ∃ σ : Equiv.Perm (Fin n),
    IsUpperUnit U1 ∧ IsUpperUnit U2 ∧ M = U1 * σ.permMatrix R * U2

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Matrix (Fin 2) (Fin 2) R), IsUnit M →
    (HasIntegralBruhat M ↔ M 1 0 = 0 ∨ IsUnit (M 1 0)) := by
  sorry

end OMA.S_mo_498193
