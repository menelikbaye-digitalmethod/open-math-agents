import OMAStatements.S_oeis_a178520
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a178520 {R : Type} [CommRing R] (b c u P I D : R) (h1 : D * P = u) (hI : P * I = 1)
    (h3 : b * u + c * P = 0) : b * D + c = 0 := by
  grobner

theorem ident_oeis_a178520 {R : Type} [CommRing R] (X G : R) (h : (G + X ^ 2) * (1 - X * G) = 1) :
    (X + X ^ 2 + X ^ 3 - 82 * X ^ 4 + 10 * X ^ 5 + 42 * X ^ 6 + X ^ 7 + 5 * X ^ 8 + 21 * X ^ 9) * (-2 * X + G ^ 2 + 3 * X ^ 2 * G) + ((1 + 3 * X + 11 * X ^ 2 - 43 * X ^ 3 - 5 * X ^ 4 - 21 * X ^ 5 - 2 * X ^ 6 - 10 * X ^ 7 - 42 * X ^ 8) * G - (1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7)) * (1 - 2 * X * G - X ^ 3) = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a178520.main := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1
  have h1' : d⁄dX ℚ G * (1 - 2 * X * G - X ^ 3) = (-2 * X + G ^ 2 + 3 * X ^ 2 * G) := by linear_combination h1
  have key : (d⁄dX ℚ (X * G)) + 2 * (X * (G)) + (X * (d⁄dX ℚ (X * G))) + 10 * (X * (X * (G))) + (X * (X * (d⁄dX ℚ (X * G)))) + 39 * (X * (X * (X * (G)))) - 82 * (X * (X * (X * (d⁄dX ℚ (X * G))))) - 15 * (X * (X * (X * (X * (G))))) + 10 * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))) - 63 * (X * (X * (X * (X * (X * (G)))))) + 42 * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))) - 3 * (X * (X * (X * (X * (X * (X * (G))))))) + (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))))) - 15 * (X * (X * (X * (X * (X * (X * (X * (G)))))))) + 5 * (X * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))))) - 63 * (X * (X * (X * (X * (X * (X * (X * (X * (G))))))))) + 21 * (X * (X * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))))))) = 1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a178520 (X + X ^ 2 + X ^ 3 - 82 * X ^ 4 + 10 * X ^ 5 + 42 * X ^ 6 + X ^ 7 + 5 * X ^ 8 + 21 * X ^ 9) ((1 + 3 * X + 11 * X ^ 2 - 43 * X ^ 3 - 5 * X ^ 4 - 21 * X ^ 5 - 2 * X ^ 6 - 10 * X ^ 7 - 42 * X ^ 8) * G - (1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7)) _ _ _ _ h1'
      (PowerSeries.mul_inv_cancel _ (by simp [c0, ← map_ofNat (C (R := ℚ))] <;> norm_num)) (ident_oeis_a178520 X G hG)
  have := congrArg (coeff (m + 8)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
