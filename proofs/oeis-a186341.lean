import OMAStatements.S_oeis_a186341
import Mathlib
open PowerSeries OMA.S_oeis_a186341

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a186341.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 2 * X - 2 * X ^ 2 + 3 * X ^ 3 - S) * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3)⁻¹ with e
  have q : C 4 * D A - C 20 * D A * X - C 8 * D A * X ^ 2 + C 152 * D A * X ^ 3 - C 88 * D A * X ^ 4 - C 352 * D A * X ^ 5 + C 228 * D A * X ^ 6 + C 348 * D A * X ^ 7 - C 136 * D A * X ^ 8 - C 128 * D A * X ^ 9 + C 24 * A * X - C 84 * A * X ^ 2 - C 12 * A * X ^ 3 + C 240 * A * X ^ 4 - C 36 * A * X ^ 5 - C 228 * A * X ^ 6 - C 32 * A * X ^ 7 + C 64 * A * X ^ 8 =
      C 8 * X - C 28 * X ^ 2 - C 4 * X ^ 3 + C 80 * X ^ 4 + C 20 * X ^ 5 - C 124 * X ^ 6 - C 48 * X ^ 7 + C 48 * X ^ 8 := mul_left_cancel₀ (a := (-1 + X : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1) (A * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3) - (1 - 2 * X - 2 * X ^ 2 + 3 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d] at h
    simp only [map_ofNat, map_one]
    linear_combination h)
  have c := congrArg (coeff (k + 10)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
