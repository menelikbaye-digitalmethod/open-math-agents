import Mathlib

/-!
Source: https://mathoverflow.net/questions/483772

This is the rational version with the requested irreducibility over ℚ.
The same forms, with coefficients extended to ℂ, also give the complex example.
-/
namespace OMA.S_mo_483772

theorem main :
    ∃ A B : MvPolynomial (Fin 4) ℚ, A ≠ 0 ∧ B ≠ 0 ∧
      A.IsHomogeneous 2 ∧ B.IsHomogeneous 3 ∧
      Irreducible (4 * A ^ 3 + 27 * B ^ 2) ∧
      ∃ L : Fin 6 → MvPolynomial (Fin 4) (AlgebraicClosure ℚ),
        (∀ i, (L i).IsHomogeneous 1 ∧ L i ≠ 0) ∧
        (∀ i j, i ≠ j → ∀ c : AlgebraicClosure ℚ, L i ≠ MvPolynomial.C c * L j) ∧
        MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (4 * A ^ 3 + 27 * B ^ 2) =
          ∏ i, L i := by sorry

end OMA.S_mo_483772
