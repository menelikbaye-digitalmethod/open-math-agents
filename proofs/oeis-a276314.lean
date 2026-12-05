import OMAStatements.S_oeis_a276314
import Mathlib

/-! `G` is the compositional inverse of `Q = G - G ^ 2 - 3 * G ^ 3`, so `G' * Q'(G) = 1` and the higher derivatives of `G`
are polynomials in `G` and `G'` divided by `Q'(G)`. The recurrence is the coefficient of `X ^ n` in a linear
differential equation for `G` with polynomial coefficients, written with the operator `F ↦ (X * F)'`, which
multiplies the `i`-th coefficient by `i + 1`. Clearing the unit `Q'(G)` and substituting `X = Q(G)` turns the
differential equation into a polynomial identity in `G`. -/

theorem elim_oeis_a276314 {R : Type} [CommRing R] (a b c e P q r s D E F : R) (h1 : D * P = 1)
    (h2 : E * P = q * D ^ 2) (h3 : F * P = r * D ^ 3 + s * D * E)
    (h4 : a * (r * P + s * q) + b * q * P ^ 2 + c * P ^ 4 + e * P ^ 5 = 0) :
    a * F + b * E + c * D + e = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a276314.main := by
  intro G h0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have h1 := congrArg (d⁄dX ℚ) hG
  have h2 := congrArg (d⁄dX ℚ) h1
  have h3 := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1 h2 h3
  have h1' : d⁄dX ℚ G * (1 - 2 * G - 9 * G ^ 2) = 1 := by linear_combination -h1
  have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (1 - 2 * G - 9 * G ^ 2) = (2 + 18 * G) * d⁄dX ℚ G ^ 2 := by
    linear_combination -h2
  have h3' : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)) * (1 - 2 * G - 9 * G ^ 2) = 18 * d⁄dX ℚ G ^ 3 + (6 + 54 * G) * d⁄dX ℚ G * d⁄dX ℚ (d⁄dX ℚ G) := by
    linear_combination -h3
  have key : 338 * G - 169 * (d⁄dX ℚ (X * G)) - 338 * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 169 * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 2860 * (X * (G)) - 3198 * (X * (d⁄dX ℚ (X * G))) + 169 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 169 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 31740 * (X * (X * (G))) + 48829 * (X * (X * (d⁄dX ℚ (X * G)))) - 8408 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 7277 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 73224 * (X * (X * (X * (G)))) + 149418 * (X * (X * (X * (d⁄dX ℚ (X * G))))) - 47871 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 17253 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) = -156 * X ^ 2 - 1230 * X ^ 3 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a276314 (169 * X ^ 3 + 169 * X ^ 4 - 7277 * X ^ 5 - 17253 * X ^ 6) (676 * X ^ 2 + 1183 * X ^ 3 - 52070 * X ^ 4 - 151389 * X ^ 5) (-1508 * X ^ 2 - 27334 * X ^ 3 - 114966 * X ^ 4) ((1404 * X ^ 2 + 11070 * X ^ 3) * G - (-156 * X ^ 2 - 1230 * X ^ 3)) _ _ _ _ _ _ _ h1' h2' h3'
      (by rw [hG]; ring)
  have := congrArg (coeff (m + 4)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
