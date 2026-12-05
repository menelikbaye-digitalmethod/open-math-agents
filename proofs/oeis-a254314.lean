import OMAStatements.S_oeis_a254314
import Mathlib
open PowerSeries OMA.S_oeis_a254314

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a254314.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (3 - 6 * X + X ^ 2 - S) * (2 - 4 * X)⁻¹ with e
  have q : -C 4 * D A + C 40 * D A * X - C 136 * D A * X ^ 2 + C 192 * D A * X ^ 3 - C 100 * D A * X ^ 4 + C 8 * D A * X ^ 5 - C 8 * A + C 40 * A * X - C 72 * A * X ^ 2 + C 56 * A * X ^ 3 - C 8 * A * X ^ 4 =
      -C 12 + C 56 * X - C 84 * X ^ 2 + C 48 * X ^ 3 := by
    have h := o S (-1) (A * (2 - 4 * X) - (3 - 6 * X + X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d, map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination -1 / 4 * c
