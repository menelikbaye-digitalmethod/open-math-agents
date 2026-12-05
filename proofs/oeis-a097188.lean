import OMAStatements.S_oeis_a097188
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a097188 {R : Type} [CommRing R] (b c u P I D : R) (h1 : D * P = u) (hI : P * I = 1)
    (h3 : b * u + c * P = 0) : b * D + c = 0 := by
  grobner

theorem ident_oeis_a097188 {R : Type} [CommRing R] (X G : R) (h : G * (1 - 3 * X * G + 3 * X ^ 2 * G ^ 2) = 1) :
    (X - 9 * X ^ 2) * (3 * G ^ 2 - 6 * X * G ^ 3) + ((1 - 6 * X) * G - 1) * (1 - 6 * X * G + 9 * X ^ 2 * G ^ 2) = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a097188.main := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1
  have h1' : d⁄dX ℚ G * (1 - 6 * X * G + 9 * X ^ 2 * G ^ 2) = (3 * G ^ 2 - 6 * X * G ^ 3) := by linear_combination h1
  have key : (d⁄dX ℚ (X * G)) + 3 * (X * (G)) - 9 * (X * (d⁄dX ℚ (X * G))) = 1 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a097188 (X - 9 * X ^ 2) ((1 - 6 * X) * G - 1) _ _ _ _ h1'
      (PowerSeries.mul_inv_cancel _ (by simp [c0, ← map_ofNat (C (R := ℚ))] <;> norm_num)) (ident_oeis_a097188 X G hG)
  have := congrArg (coeff (m + 1)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
