import OMAStatements.S_oeis_a294159
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a294159 {R : Type} [CommRing R] (b c u P I D : R) (h1 : D * P = u) (hI : P * I = 1)
    (h3 : b * u + c * P = 0) : b * D + c = 0 := by
  grobner

theorem ident_oeis_a294159 {R : Type} [CommRing R] (X G : R) (h : (X ^ 3 + X ^ 2 + 3 * X - 1) * (G ^ 2 - G) + X = 0) :
    (X - 3 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) * (-1 + 3 * G - 3 * G ^ 2 + 2 * X * G - 2 * X * G ^ 2 + 3 * X ^ 2 * G - 3 * X ^ 2 * G ^ 2) + ((-2 * X + 2 * X ^ 2 - 4 * X ^ 3) * G - (-X + X ^ 2 - 2 * X ^ 3)) * (1 - 2 * G - 3 * X + 6 * X * G - X ^ 2 + 2 * X ^ 2 * G - X ^ 3 + 2 * X ^ 3 * G) = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a294159.main := by
  intro G h0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using h0
  have h1 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1
  have h1' : d⁄dX ℚ G * (1 - 2 * G - 3 * X + 6 * X * G - X ^ 2 + 2 * X ^ 2 * G - X ^ 3 + 2 * X ^ 3 * G) = (-1 + 3 * G - 3 * G ^ 2 + 2 * X * G - 2 * X * G ^ 2 + 3 * X ^ 2 * G - 3 * X ^ 2 * G ^ 2) := by linear_combination h1
  have key : -G + (d⁄dX ℚ (X * G)) + (X * (G)) - 3 * (X * (d⁄dX ℚ (X * G))) + 4 * (X * (X * (G))) - 2 * (X * (X * (d⁄dX ℚ (X * G)))) - 6 * (X * (X * (X * (G)))) + 2 * (X * (X * (X * (d⁄dX ℚ (X * G))))) - (X * (X * (X * (X * (G))))) + (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))) - (X * (X * (X * (X * (X * (G)))))) + (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))) = -X + X ^ 2 - 2 * X ^ 3 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a294159 (X - 3 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) ((-2 * X + 2 * X ^ 2 - 4 * X ^ 3) * G - (-X + X ^ 2 - 2 * X ^ 3)) _ _ _ _ h1'
      (PowerSeries.mul_inv_cancel _ (by simp [c0, ← map_ofNat (C (R := ℚ))] <;> norm_num)) (ident_oeis_a294159 X G hG)
  have := congrArg (coeff (m + 5)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
