import OMAStatements.S_oeis_a200753
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a200753 {R : Type} [CommRing R] (a b c u v w z P I D E : R) (h1 : D * P = u)
    (h2 : E * P = v + w * D + z * D ^ 2) (hI : P * I = 1)
    (h3 : a * (v * P ^ 2 + w * u * P + z * u ^ 2) + b * u * P ^ 2 + c * P ^ 3 = 0) :
    a * E + b * D + c = 0 := by
  grobner

theorem ident_oeis_a200753 {R : Type} [CommRing R] (X G : R) (h : G = 1 + (X - X ^ 2) * G ^ 3) :
    (4 * X ^ 2 - 39 * X ^ 3 + 116 * X ^ 4 - 135 * X ^ 5 + 54 * X ^ 6) * ((-2 * G ^ 3) * (1 - 3 * X * G ^ 2 + 3 * X ^ 2 * G ^ 2) ^ 2 + (6 * G ^ 2 - 12 * X * G ^ 2) * (G ^ 3 - 2 * X * G ^ 3) * (1 - 3 * X * G ^ 2 + 3 * X ^ 2 * G ^ 2) + (6 * X * G - 6 * X ^ 2 * G) * (G ^ 3 - 2 * X * G ^ 3) ^ 2) + (6 * X - 70 * X ^ 2 + 232 * X ^ 3 - 324 * X ^ 4 + 162 * X ^ 5) * (G ^ 3 - 2 * X * G ^ 3) * (1 - 3 * X * G ^ 2 + 3 * X ^ 2 * G ^ 2) ^ 2 + ((-6 * X + 36 * X ^ 2 - 72 * X ^ 3 + 48 * X ^ 4) * G) * (1 - 3 * X * G ^ 2 + 3 * X ^ 2 * G ^ 2) ^ 3 = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a200753.main := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  have h2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1 h2
  have h1' : d⁄dX ℚ G * (1 - 3 * X * G ^ 2 + 3 * X ^ 2 * G ^ 2) = (G ^ 3 - 2 * X * G ^ 3) := by linear_combination h1
  have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (1 - 3 * X * G ^ 2 + 3 * X ^ 2 * G ^ 2) = (-2 * G ^ 3) + (6 * G ^ 2 - 12 * X * G ^ 2) * d⁄dX ℚ G + (6 * X * G - 6 * X ^ 2 * G) * d⁄dX ℚ G ^ 2 := by
    linear_combination h2
  have key : 2 * G - 6 * (d⁄dX ℚ (X * G)) + 4 * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))) - 14 * (X * (G)) + 47 * (X * (d⁄dX ℚ (X * G))) - 39 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 36 * (X * (X * (G))) - 116 * (X * (X * (d⁄dX ℚ (X * G)))) + 116 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 18 * (X * (X * (X * (G)))) + 81 * (X * (X * (X * (d⁄dX ℚ (X * G))))) - 135 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 6 * (X * (X * (X * (X * (G))))) + 54 * (X * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) = 0 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a200753 (4 * X ^ 2 - 39 * X ^ 3 + 116 * X ^ 4 - 135 * X ^ 5 + 54 * X ^ 6) (6 * X - 70 * X ^ 2 + 232 * X ^ 3 - 324 * X ^ 4 + 162 * X ^ 5) ((-6 * X + 36 * X ^ 2 - 72 * X ^ 3 + 48 * X ^ 4) * G) _ _ _ _ _ _ _ _ h1' h2'
      (PowerSeries.mul_inv_cancel _ (by simp [c0])) (ident_oeis_a200753 X G hG)
  have := congrArg (coeff (m + 4)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
