import Mathlib

/-!
# Elementary symmetric polynomials of squared pairwise differences

Source: https://mathoverflow.net/questions/365680
Credit: @harryxo

For n > 1, express the k-th elementary symmetric polynomial of the
squared differences (x_i - x_j)², for i > j, in the elementary
symmetric polynomials of x_1, ..., x_n.

Formalization notes

* `LowerPair n` indexes each pair of distinct variables once, with the
  larger index first. Each pair contributes its own squared difference.
* With formal elementary symmetric inputs e_1, ..., e_n, let f(Y) be the
  monic polynomial with coefficients (-1)^j e_j at degree n - j and e_0 = 1.
  The formula is (-1)^k times the coefficient of T^(n + 2(m - k)) in
  the Sylvester resultant of f(Y) and f(Y + T), where m is the pair count.
* The equality is in the integer multivariate polynomial ring. Substitution
  of the actual elementary symmetric polynomials for the formal inputs
  therefore gives a polynomial identity valid over any commutative ring.
-/

namespace OMA.S_mo_365680

open scoped BigOperators

abbrev LowerPair (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

noncomputable def fromElementary {R : Type*} [CommRing R] {n : ℕ}
    (e : Fin (n + 1) → R) : Polynomial R :=
  ∑ j : Fin (n + 1),
    (-1) ^ (j : ℕ) * (Polynomial.C (e j) * Polynomial.X ^ (n - (j : ℕ)))

noncomputable def shiftedResultant {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) : Polynomial R :=
  let fY := f.map (Polynomial.C : R →+* Polynomial R)
  fY.resultant (fY.comp (Polynomial.X + Polynomial.C Polynomial.X)) n n

noncomputable def expression (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  let f := fromElementary (n := n) (fun j => Fin.cases 1 MvPolynomial.X j)
  (-1) ^ k * (shiftedResultant n f).coeff (n + 2 * (Fintype.card (LowerPair n) - k))

theorem main : ∀ (n : ℕ), 1 < n → ∀ (k : ℕ), k ≤ Fintype.card (LowerPair n) →
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1))
      (expression n k) =
    MvPolynomial.aeval
      (fun p : LowerPair n => (MvPolynomial.X p.val.1 - MvPolynomial.X p.val.2) ^ 2)
      (MvPolynomial.esymm (LowerPair n) ℤ k) := by
  sorry

end OMA.S_mo_365680
