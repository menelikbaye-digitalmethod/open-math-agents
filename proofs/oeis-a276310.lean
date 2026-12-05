import OMAStatements.S_oeis_a276310
import Mathlib

/-! `G` is the compositional inverse of `Q = G - 2 * G ^ 2 - 2 * G ^ 3`, so `G' * Q'(G) = 1` and the higher derivatives of `G`
are polynomials in `G` and `G'` divided by `Q'(G)`. The recurrence is the coefficient of `X ^ n` in a linear
differential equation for `G` with polynomial coefficients, written with the operator `F ↦ (X * F)'`, which
multiplies the `i`-th coefficient by `i + 1`. Clearing the unit `Q'(G)` and substituting `X = Q(G)` turns the
differential equation into a polynomial identity in `G`. -/

theorem elim_oeis_a276310 {R : Type} [CommRing R] (a b c P q D E : R) (h1 : D * P = 1) (h2 : E * P = q * D ^ 2)
    (h3 : a * q + b * P ^ 2 + c * P ^ 3 = 0) : a * E + b * D + c = 0 := by
  grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a276310.main := by
  intro G h0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have h1 := congrArg (d⁄dX ℚ) hG
  have h2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1 h2
  have h1' : d⁄dX ℚ G * (1 - 4 * G - 6 * G ^ 2) = 1 := by linear_combination -h1
  have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (1 - 4 * G - 6 * G ^ 2) = (4 + 12 * G) * d⁄dX ℚ G ^ 2 := by
    linear_combination -h2
  have key : 6 * G - 9 * (d⁄dX ℚ (X * G)) + 3 * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))) - 39 * (X * (G)) + 65 * (X * (d⁄dX ℚ (X * G))) - 26 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 24 * (X * (X * (G))) + 54 * (X * (X * (d⁄dX ℚ (X * G)))) - 27 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) = -X ^ 2 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a276310 (3 * X ^ 2 - 26 * X ^ 3 - 27 * X ^ 4) (-13 * X ^ 2 - 27 * X ^ 3) (3 * X ^ 2 * G - (-X ^ 2)) _ _ _ _ h1' h2'
      (by rw [hG]; ring)
  have := congrArg (coeff (m + 3)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
