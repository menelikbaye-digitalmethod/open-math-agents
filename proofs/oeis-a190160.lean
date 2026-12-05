import OMAStatements.S_oeis_a190160
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a190160 {R : Type} [CommRing R] (b c u P I D : R) (h1 : D * P = u) (hI : P * I = 1)
    (h3 : b * u + c * P = 0) : b * D + c = 0 := by
  grobner

theorem ident_oeis_a190160 {R : Type} [CommRing R] (X G : R) (h : (1 - X) * G = (1 - X) + X * (1 - X) * G + X ^ 2 * G * (X + (1 - X) ^ 2 * (G - X * G - 1))) :
    (X - 5 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 + 9 * X ^ 7 - 15 * X ^ 8 + 7 * X ^ 9 - X ^ 10) * (-1 + 2 * G - 4 * X * G + 2 * X * G ^ 2 + 9 * X ^ 2 * G - 9 * X ^ 2 * G ^ 2 - 4 * X ^ 3 * G + 12 * X ^ 3 * G ^ 2 - 5 * X ^ 4 * G ^ 2) + ((2 - 11 * X + 22 * X ^ 2 - 15 * X ^ 3 - 7 * X ^ 4 + 18 * X ^ 5 - 9 * X ^ 6 - 9 * X ^ 7 + 7 * X ^ 8 - X ^ 9) * G - (2 - 8 * X + 10 * X ^ 2 + 4 * X ^ 3 - 14 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6)) * (1 - 2 * X + 2 * X ^ 2 - 2 * X ^ 2 * G - 3 * X ^ 3 + 6 * X ^ 3 * G + X ^ 4 - 6 * X ^ 4 * G + 2 * X ^ 5 * G) = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190160.main := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1
  have h1' : d⁄dX ℚ G * (1 - 2 * X + 2 * X ^ 2 - 2 * X ^ 2 * G - 3 * X ^ 3 + 6 * X ^ 3 * G + X ^ 4 - 6 * X ^ 4 * G + 2 * X ^ 5 * G) = (-1 + 2 * G - 4 * X * G + 2 * X * G ^ 2 + 9 * X ^ 2 * G - 9 * X ^ 2 * G ^ 2 - 4 * X ^ 3 * G + 12 * X ^ 3 * G ^ 2 - 5 * X ^ 4 * G ^ 2) := by linear_combination h1
  have key : G + (d⁄dX ℚ (X * G)) - 6 * (X * (G)) - 5 * (X * (d⁄dX ℚ (X * G))) + 14 * (X * (X * (G))) + 8 * (X * (X * (d⁄dX ℚ (X * G)))) - 13 * (X * (X * (X * (G)))) - 2 * (X * (X * (X * (d⁄dX ℚ (X * G))))) + (X * (X * (X * (X * (G))))) - 8 * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))) + 12 * (X * (X * (X * (X * (X * (G)))))) + 6 * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))) - 18 * (X * (X * (X * (X * (X * (X * (G))))))) + 9 * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))))) + 6 * (X * (X * (X * (X * (X * (X * (X * (G)))))))) - 15 * (X * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))))) + 7 * (X * (X * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))))))) - (X * (X * (X * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))))))) = 2 - 8 * X + 10 * X ^ 2 + 4 * X ^ 3 - 14 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a190160 (X - 5 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 + 9 * X ^ 7 - 15 * X ^ 8 + 7 * X ^ 9 - X ^ 10) ((2 - 11 * X + 22 * X ^ 2 - 15 * X ^ 3 - 7 * X ^ 4 + 18 * X ^ 5 - 9 * X ^ 6 - 9 * X ^ 7 + 7 * X ^ 8 - X ^ 9) * G - (2 - 8 * X + 10 * X ^ 2 + 4 * X ^ 3 - 14 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6)) _ _ _ _ h1'
      (PowerSeries.mul_inv_cancel _ (by simp [c0])) (ident_oeis_a190160 X G hG)
  have := congrArg (coeff (m + 9)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
