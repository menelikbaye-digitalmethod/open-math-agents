import OMAStatements.S_oeis_a274295
import Mathlib
open PowerSeries OMA.S_oeis_a274295

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a274295.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 3 + 8 * X ^ 4 - 16 * X ^ 5 + (X ^ 2 - 2 * X ^ 3 + 2 * X ^ 5 - X ^ 6) * S) * (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 4 * X ^ 4)⁻¹ with e
  have q : -C 2 * D A * X + C 14 * D A * X ^ 2 - C 28 * D A * X ^ 3 + C 12 * D A * X ^ 4 + C 22 * D A * X ^ 5 - C 26 * D A * X ^ 6 + C 8 * D A * X ^ 7 + C 4 * A - C 22 * A * X + C 28 * A * X ^ 2 + C 28 * A * X ^ 3 - C 92 * A * X ^ 4 + C 74 * A * X ^ 5 - C 20 * A * X ^ 6 =
      C 4 - C 20 * X + C 20 * X ^ 2 + C 34 * X ^ 3 - C 80 * X ^ 4 + C 110 * X ^ 5 + C 28 * X ^ 6 + C 48 * X ^ 7 := mul_left_cancel₀ (a := (-C 1 * X + C 6 * X ^ 2 - C 9 * X ^ 3 + C 4 * X ^ 4 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 1) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (X ^ 2 - 2 * X ^ 3 + 2 * X ^ 5 - X ^ 6) (A * (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 4 * X ^ 4) - (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 3 + 8 * X ^ 4 - 16 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d] at h
    simp only [map_ofNat, map_one]
    linear_combination h)
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 2 * c
