import Mathlib

/-! Source: https://mathoverflow.net/questions/503992 -/

namespace OMA.S_mo_503992

open MvPolynomial

abbrev Bivariate := MvPolynomial (Fin 2) ℂ

-- The parameter t in Laurent series is x^(-1/m).
abbrev Series := HahnSeries ℤ ℂ

noncomputable def atInfinity (m : ℕ) : Bivariate →ₐ[ℂ] Polynomial Series :=
  MvPolynomial.aeval ![Polynomial.C (HahnSeries.single (-(m : ℤ)) (1 : ℂ)), Polynomial.X]

theorem main : ∀ (m n : ℕ) (f : Bivariate) (a : Series) (r : Fin n → Series),
    0 < m → a ≠ 0 →
    atInfinity m f = Polynomial.C a * ∏ i, (Polynomial.X - Polynomial.C (r i)) →
    (∀ i (j : ℤ), j < -(n : ℤ) → (r i).coeff j = 0) →
    (∀ i, Even (Set.ncard {k : Fin n | ∀ j : ℕ, 1 ≤ j → j ≤ n →
      (r i).coeff (-(j : ℤ)) = (r k).coeff (-(j : ℤ))})) →
    ∃ p q : Bivariate, f = p ^ 2 + q ∧
      weightedTotalDegree' (![n, m] : Fin 2 → ℕ) q + ↑(max (2 * m) (2 * n)) ≤
        weightedTotalDegree' (![n, m] : Fin 2 → ℕ) f := by sorry

end OMA.S_mo_503992
