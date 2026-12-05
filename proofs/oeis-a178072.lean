import OMAStatements.S_oeis_a178072
import Mathlib
open PowerSeries OMA.S_oeis_a178072

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a178072.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 + 2 * X + X ^ 2 - S) * (4 + 2 * X ^ 2)⁻¹ with e
  have q : C 8 * D (D A) + C 8 * D (D A) * X - C 108 * D (D A) * X ^ 2 + C 244 * D (D A) * X ^ 3 - C 48 * D (D A) * X ^ 4 + C 160 * D (D A) * X ^ 5 + C 4 * D (D A) * X ^ 6 + C 20 * D (D A) * X ^ 7 + C 16 * D A - C 144 * D A * X + C 456 * D A * X ^ 2 - C 288 * D A * X ^ 3 + C 808 * D A * X ^ 4 + C 24 * D A * X ^ 5 + C 136 * D A * X ^ 6 + C 24 * A - C 408 * A * X - C 312 * A * X ^ 2 + C 152 * A * X ^ 3 =
      C 16 - C 168 * X - C 144 * X ^ 2 + C 136 * X ^ 3 - C 96 * X ^ 4 := by
    have h := o S (-1) (A * (4 + 2 * X ^ 2) - (1 + 2 * X + X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d, map_ofNat] at h h2 ⊢
    linear_combination (-1 - 5 * X) * h2 + (-4) * h
  have c := congrArg (coeff (k + 6)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
