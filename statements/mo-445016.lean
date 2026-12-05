import Mathlib

/-!
# The disputed coefficient in the Jack polynomial determinant

Source: https://mathoverflow.net/questions/445016

The question asks whether the entry indexed by the partitions (2,2) and (2,1,1)
in the determinant for the Jack polynomial of (4) is 2, as printed in Example 2
of Lapointe, Lascoux and Morse, or 4, as obtained by applying the printed
multiplicity formula to the sorted partition.

Formalization notes.
* The operator is the Calogero–Sutherland Hamiltonian in equation (2) of
  https://doi.org/10.37236/1539, with five variables as in the worked example.
  The variables are indexed from zero. The Euler derivatives act in the
  polynomial ring, and the denominators belong to its fraction field.
* The monomial symmetric polynomial for (2,2) sums once over each unordered
  pair of variables. The coefficient of the monomial with exponent vector
  (2,1,1,0,0) gives the coefficient of the monomial symmetric polynomial
  indexed by (2,1,1).
* For every rational value of the Jack parameter, main asserts that the
  Hamiltonian has a polynomial output whose disputed coefficient is 2.
  This keeps the parameter arbitrary in the formula, which is affine in it.
-/

namespace OMA.S_mo_445016

open Finset MvPolynomial
open scoped BigOperators

abbrev R := MvPolynomial (Fin 5) ℚ
abbrev K := FractionRing R

noncomputable def m22 : R :=
  ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j), X i ^ 2 * X j ^ 2

noncomputable def euler (i : Fin 5) (p : R) : R := X i * pderiv i p

noncomputable def hamiltonian (α : ℚ) (p : R) : K :=
  algebraMap R K (C (α / 2) * ∑ i, euler i (euler i p)) +
    algebraMap R K (C (1 / 2 : ℚ)) *
      ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
        algebraMap R K ((X i + X j) * (euler i p - euler j p)) /
          algebraMap R K (X i - X j)

noncomputable def exponent211 : Fin 5 →₀ ℕ :=
  Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1

theorem main : ∀ α : ℚ, ∃ p : R, hamiltonian α m22 = algebraMap R K p ∧
    p.coeff exponent211 = 2 := by
  sorry

end OMA.S_mo_445016
