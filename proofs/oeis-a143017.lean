import OMAStatements.S_oeis_a143017
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a143017 {R : Type} [CommRing R] (a b c u v w z P I D E : R) (h1 : D * P = u)
    (h2 : E * P = v + w * D + z * D ^ 2) (hI : P * I = 1)
    (h3 : a * (v * P ^ 2 + w * u * P + z * u ^ 2) + b * u * P ^ 2 + c * P ^ 3 = 0) :
    a * E + b * D + c = 0 := by
  grobner

theorem ident_oeis_a143017 {R : Type} [CommRing R] (X G : R) (h : X * G ^ 3 + (4 * X - 2) * G ^ 2 + (4 * X - 1) * G + X = 0) :
    (-8 * X ^ 2 + 8 * X ^ 3 + 4 * X ^ 4 + 140 * X ^ 5 + 50 * X ^ 6 + 196 * X ^ 7 - 45 * X ^ 8) * (0 * (-1 - 4 * G + 4 * X + 8 * X * G + 3 * X * G ^ 2) ^ 2 + (-8 - 16 * G - 6 * G ^ 2) * (-1 - 4 * G - 4 * G ^ 2 - G ^ 3) * (-1 - 4 * G + 4 * X + 8 * X * G + 3 * X * G ^ 2) + (4 - 8 * X - 6 * X * G) * (-1 - 4 * G - 4 * G ^ 2 - G ^ 3) ^ 2) + (-16 * X + 44 * X ^ 2 + 48 * X ^ 3 + 190 * X ^ 4 + 164 * X ^ 5 + 264 * X ^ 6 - 90 * X ^ 7) * (-1 - 4 * G - 4 * G ^ 2 - G ^ 3) * (-1 - 4 * G + 4 * X + 8 * X * G + 3 * X * G ^ 2) ^ 2 + ((28 * X + 72 * X ^ 2 + 18 * X ^ 3 + 100 * X ^ 4) * G - (-16 * X - 24 * X ^ 2 - 48 * X ^ 4)) * (-1 - 4 * G + 4 * X + 8 * X * G + 3 * X * G ^ 2) ^ 3 = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a143017.main := by
  intro G h0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 0 := by simpa using h0
  have h1 := congrArg (d⁄dX ℚ) hG
  have h2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1 h2
  have h1' : d⁄dX ℚ G * (-1 - 4 * G + 4 * X + 8 * X * G + 3 * X * G ^ 2) = (-1 - 4 * G - 4 * G ^ 2 - G ^ 3) := by linear_combination h1
  have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (-1 - 4 * G + 4 * X + 8 * X * G + 3 * X * G ^ 2) = 0 + (-8 - 16 * G - 6 * G ^ 2) * d⁄dX ℚ G + (4 - 8 * X - 6 * X * G) * d⁄dX ℚ G ^ 2 := by
    linear_combination h2
  have key : 8 * (d⁄dX ℚ (X * G)) - 8 * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 20 * (X * (d⁄dX ℚ (X * G))) + 8 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 32 * (X * (X * (G))) + 36 * (X * (X * (d⁄dX ℚ (X * G)))) + 4 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) + 108 * (X * (X * (X * (G)))) - 230 * (X * (X * (X * (d⁄dX ℚ (X * G))))) + 140 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 36 * (X * (X * (X * (X * (G))))) + 14 * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))) + 50 * (X * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) + 128 * (X * (X * (X * (X * (X * (G)))))) - 324 * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))) + 196 * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))))) + 45 * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))))) - 45 * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))))) = -16 * X - 24 * X ^ 2 - 48 * X ^ 4 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a143017 (-8 * X ^ 2 + 8 * X ^ 3 + 4 * X ^ 4 + 140 * X ^ 5 + 50 * X ^ 6 + 196 * X ^ 7 - 45 * X ^ 8) (-16 * X + 44 * X ^ 2 + 48 * X ^ 3 + 190 * X ^ 4 + 164 * X ^ 5 + 264 * X ^ 6 - 90 * X ^ 7) ((28 * X + 72 * X ^ 2 + 18 * X ^ 3 + 100 * X ^ 4) * G - (-16 * X - 24 * X ^ 2 - 48 * X ^ 4)) _ _ _ _ _ _ _ _ h1' h2'
      (PowerSeries.mul_inv_cancel _ (by simp [c0])) (ident_oeis_a143017 X G hG)
  have := congrArg (coeff (m + 6)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
