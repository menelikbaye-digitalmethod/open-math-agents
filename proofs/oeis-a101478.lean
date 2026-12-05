import OMAStatements.S_oeis_a101478
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a101478 {R : Type} [CommRing R] (a b c e u v w z t0 t1 t2 t3 s0 s1 P I D E F : R)
    (h1 : D * P = u) (h2 : E * P = v + w * D + z * D ^ 2)
    (h3 : F * P = t0 + t1 * D + t2 * D ^ 2 + t3 * D ^ 3 + (s0 + s1 * D) * E) (hI : P * I = 1)
    (h4 : a * (t0 * P ^ 4 + t1 * u * P ^ 3 + t2 * u ^ 2 * P ^ 2 + t3 * u ^ 3 * P +
        (s0 * P + s1 * u) * (v * P ^ 2 + w * u * P + z * u ^ 2)) +
      b * (v * P ^ 2 + w * u * P + z * u ^ 2) * P ^ 2 + c * u * P ^ 4 + e * P ^ 5 = 0) :
    a * F + b * E + c * D + e = 0 := by
  have e1 : E * P ^ 3 = v * P ^ 2 + w * u * P + z * u ^ 2 := by
    linear_combination P ^ 2 * h2 + (w * P + z * (D * P + u)) * h1
  have e2 : F * P ^ 5 = t0 * P ^ 4 + t1 * u * P ^ 3 + t2 * u ^ 2 * P ^ 2 + t3 * u ^ 3 * P +
      (s0 * P + s1 * u) * (v * P ^ 2 + w * u * P + z * u ^ 2) := by
    linear_combination P ^ 4 * h3 + (t1 * P ^ 3 + t2 * P ^ 2 * (D * P + u) +
      t3 * P * (D ^ 2 * P ^ 2 + D * P * u + u ^ 2) + s1 * E * P ^ 3) * h1 + (s0 * P + s1 * u) * e1
  linear_combination I ^ 5 * (a * e2 + b * P ^ 2 * e1 + c * P ^ 4 * h1 + h4) -
    (a * F + b * E + c * D + e) * (1 + P * I + P ^ 2 * I ^ 2 + P ^ 3 * I ^ 3 + P ^ 4 * I ^ 4) * hI

theorem ident_oeis_a101478 {R : Type} [CommRing R] (X G : R) (h : G * (1 + G ^ 2) = X * (1 + G) ^ 4) :
    (X ^ 3 - 24 * X ^ 4 + 192 * X ^ 5 - 512 * X ^ 6) * (0 * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 4 + 0 * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 3 + (36 + 72 * G + 36 * G ^ 2) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) ^ 2 * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 2 + (-6 + 24 * X + 24 * X * G) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) ^ 3 * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) + ((12 + 36 * G + 36 * G ^ 2 + 12 * G ^ 3) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) + (-18 * G + 36 * X + 72 * X * G + 36 * X * G ^ 2) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4)) * (0 * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 2 + (8 + 24 * G + 24 * G ^ 2 + 8 * G ^ 3) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) + (-6 * G + 12 * X + 24 * X * G + 12 * X * G ^ 2) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) ^ 2)) + (3 * X ^ 2 - 84 * X ^ 3 + 768 * X ^ 4 - 2304 * X ^ 5) * (0 * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 2 + (8 + 24 * G + 24 * G ^ 2 + 8 * G ^ 3) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) + (-6 * G + 12 * X + 24 * X * G + 12 * X * G ^ 2) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) ^ 2) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 2 + (-24 * X ^ 2 + 396 * X ^ 3 - 1632 * X ^ 4) * (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 4 + ((12 * X ^ 2 - 48 * X ^ 3) * G - 48 * X ^ 3) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) ^ 5 = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a101478.main := by
  intro G h0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 0 := by simpa using h0
  have h1 := congrArg (d⁄dX ℚ) hG
  have h2 := congrArg (d⁄dX ℚ) h1
  have h3 := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1 h2 h3
  have h1' : d⁄dX ℚ G * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) = (1 + 4 * G + 6 * G ^ 2 + 4 * G ^ 3 + G ^ 4) := by linear_combination h1
  have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) = 0 + (8 + 24 * G + 24 * G ^ 2 + 8 * G ^ 3) * d⁄dX ℚ G + (-6 * G + 12 * X + 24 * X * G + 12 * X * G ^ 2) * d⁄dX ℚ G ^ 2 := by
    linear_combination h2
  have h3' : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)) * (1 - 4 * X + 3 * G ^ 2 - 12 * X * G - 12 * X * G ^ 2 - 4 * X * G ^ 3) = 0 + 0 * d⁄dX ℚ G + (36 + 72 * G + 36 * G ^ 2) * d⁄dX ℚ G ^ 2 + (-6 + 24 * X + 24 * X * G) * d⁄dX ℚ G ^ 3 + ((12 + 36 * G + 36 * G ^ 2 + 12 * G ^ 3) + (-18 * G + 36 * X + 72 * X * G + 36 * X * G ^ 2) * d⁄dX ℚ G) * d⁄dX ℚ (d⁄dX ℚ G) := by
    linear_combination h3
  have key : 2 * (d⁄dX ℚ (X * G)) - 3 * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 36 * (X * (d⁄dX ℚ (X * G))) + 60 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 24 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) + 204 * (X * (X * (d⁄dX ℚ (X * G)))) - 384 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) + 192 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 48 * (X * (X * (X * (G)))) - 352 * (X * (X * (X * (d⁄dX ℚ (X * G))))) + 768 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 512 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) = 48 * X ^ 3 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a101478 (X ^ 3 - 24 * X ^ 4 + 192 * X ^ 5 - 512 * X ^ 6) (3 * X ^ 2 - 84 * X ^ 3 + 768 * X ^ 4 - 2304 * X ^ 5) (-24 * X ^ 2 + 396 * X ^ 3 - 1632 * X ^ 4) ((12 * X ^ 2 - 48 * X ^ 3) * G - 48 * X ^ 3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3'
      (PowerSeries.mul_inv_cancel _ (by simp [c0])) (ident_oeis_a101478 X G hG)
  have := congrArg (coeff (m + 4)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
