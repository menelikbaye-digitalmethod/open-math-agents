import OMAStatements.S_oeis_a006605
import Mathlib

/-! The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem elim_oeis_a006605 {R : Type} [CommRing R] (a b c e u v w z t0 t1 t2 t3 s0 s1 P I D E F : R)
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

theorem ident_oeis_a006605 {R : Type} [CommRing R] (X G : R) (h : G = 1 + X * G ^ 2 + X ^ 2 * G ^ 4) :
    (27 * X ^ 3 - 275 * X ^ 4 + 556 * X ^ 5 + 720 * X ^ 6) * (0 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 4 + 24 * G ^ 3 * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 3 + (6 + 72 * X * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4) ^ 2 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + 24 * X ^ 2 * G * (G ^ 2 + 2 * X * G ^ 4) ^ 3 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + ((6 * G + 24 * X * G ^ 3) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + (6 * X + 36 * X ^ 2 * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4)) * (2 * G ^ 4 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + (4 * G + 16 * X * G ^ 3) * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + (2 * X + 12 * X ^ 2 * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4) ^ 2)) + (108 * X ^ 2 - 1175 * X ^ 3 + 2142 * X ^ 4 + 4320 * X ^ 5) * (2 * G ^ 4 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + (4 * G + 16 * X * G ^ 3) * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + (2 * X + 12 * X ^ 2 * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4) ^ 2) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + (60 * X - 828 * X ^ 2 + 888 * X ^ 3 + 4860 * X ^ 4) * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 4 + ((-60 * X - 120 * X ^ 2 + 540 * X ^ 3) * G) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 5 = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a006605.main := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  have h2 := congrArg (d⁄dX ℚ) h1
  have h3 := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1 h2 h3
  have h1' : d⁄dX ℚ G * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) = (G ^ 2 + 2 * X * G ^ 4) := by linear_combination h1
  have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) = 2 * G ^ 4 + (4 * G + 16 * X * G ^ 3) * d⁄dX ℚ G + (2 * X + 12 * X ^ 2 * G ^ 2) * d⁄dX ℚ G ^ 2 := by
    linear_combination h2
  have h3' : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) = 0 + 24 * G ^ 3 * d⁄dX ℚ G + (6 + 72 * X * G ^ 2) * d⁄dX ℚ G ^ 2 + 24 * X ^ 2 * G * d⁄dX ℚ G ^ 3 + ((6 * G + 24 * X * G ^ 3) + (6 * X + 36 * X ^ 2 * G ^ 2) * d⁄dX ℚ G) * d⁄dX ℚ (d⁄dX ℚ G) := by
    linear_combination h3
  have key : -6 * G + 33 * (d⁄dX ℚ (X * G)) - 54 * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 27 * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 68 * (X * (G)) - 328 * (X * (d⁄dX ℚ (X * G))) + 475 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 275 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 60 * (X * (X * (G))) + 578 * (X * (X * (d⁄dX ℚ (X * G)))) - 1194 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) + 556 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 180 * (X * (X * (X * (d⁄dX ℚ (X * G))))) + 720 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) = 0 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a006605 (27 * X ^ 3 - 275 * X ^ 4 + 556 * X ^ 5 + 720 * X ^ 6) (108 * X ^ 2 - 1175 * X ^ 3 + 2142 * X ^ 4 + 4320 * X ^ 5) (60 * X - 828 * X ^ 2 + 888 * X ^ 3 + 4860 * X ^ 4) ((-60 * X - 120 * X ^ 2 + 540 * X ^ 3) * G) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3'
      (PowerSeries.mul_inv_cancel _ (by simp [c0])) (ident_oeis_a006605 X G hG)
  have := congrArg (coeff (m + 3)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
