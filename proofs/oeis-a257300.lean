import OMAStatements.S_oeis_a257300
import Mathlib
open PowerSeries OMA.S_oeis_a257300

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a257300.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (3 - 5 * X + 2 * X ^ 2 - 2 * X ^ 3 - S) * (2 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4)⁻¹ with e
  have q : -C 4 * D A + C 20 * D A * X - C 24 * D A * X ^ 2 - C 8 * D A * X ^ 3 + C 24 * D A * X ^ 4 - C 4 * D A * X ^ 5 + C 12 * D A * X ^ 6 + C 8 * A - C 48 * A * X + C 48 * A * X ^ 2 + C 4 * A * X ^ 4 + C 36 * A * X ^ 5 =
      C 4 - C 36 * X + C 24 * X ^ 2 - C 8 * X ^ 3 - C 24 * X ^ 4 := by
    have h := o S (-1) (A * (2 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4) - (3 - 5 * X + 2 * X ^ 2 - 2 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d, map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination -1 / 4 * c
