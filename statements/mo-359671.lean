import Mathlib

/-!
# Membership problem in general linear group

Source: https://mathoverflow.net/questions/359671 (user8253417, 2020-05-07; CC BY-SA).
Credit: @Toolbloxindex

Given some finitely generated free subgroup $H$ of $\operatorname{GL}_n(\mathbb{Z}[t,t^{-1}])$, and some arbitrary $\omega \in \operatorname{GL}_n(\mathbb{Z}[t,t^{-1}])$, is it decidable whether $\omega \in H$? The proposition asserts that each such subgroup admits an algorithm that decides membership for every ambient group element.

Conventions: The dimension is a natural number, including zero, with rows and columns indexed by `Fin n`. The coefficient ring is `LaurentPolynomial ℤ`, with integer coefficients and signed integer exponents. The ambient group is `Matrix.GeneralLinearGroup`, and the assumptions on the subgroup are `Subgroup.FG` and `IsFreeGroup`. Input lists give coordinates, exponents, and coefficients of monomials. Coefficients at the same entry and exponent are added, and an empty sum gives zero. Decidability means existence of a total `Computable` Boolean test for each fixed subgroup, using Mathlib's `Primcodable` instances for the list and its components. The test must be correct for every list whose coefficients agree with `AddMonoidAlgebra.coeff` at each entry of the underlying matrix of an ambient group element.

Not stated here: The conditional request for an explicit algorithm and the comments on subgroups without the freeness assumption and on recursive distortion.
-/

namespace OMA.S_mo_359671

/-- Read a Laurent coefficient at the specified matrix coordinates and exponent. -/
def coefficientFromTerms {n : ℕ} (terms : List (Fin n × Fin n × ℤ × ℤ))
    (i j : Fin n) (e : ℤ) : ℤ :=
  (terms.map fun (row, col, exponent, coeff) =>
    if row = i ∧ col = j ∧ exponent = e then coeff else 0).sum

theorem main :
    ∀ (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ))),
      ((H.FG ∧ IsFreeGroup H) →
        ∃ test : List (Fin n × Fin n × ℤ × ℤ) → Bool,
          Computable test ∧
            ∀ (ω : Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ))
              (terms : List (Fin n × Fin n × ℤ × ℤ)),
              ((∀ (i j : Fin n) (e : ℤ),
                  coefficientFromTerms terms i j e =
                    AddMonoidAlgebra.coeff ((ω : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) i j) e) →
                (test terms = true ↔ ω ∈ H))) := by
  sorry

end OMA.S_mo_359671
