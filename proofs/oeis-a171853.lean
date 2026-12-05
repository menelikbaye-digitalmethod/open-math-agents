import OMAStatements.S_oeis_a171853
import Mathlib
open PowerSeries OMA.S_oeis_a171853

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a171853.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - X ^ 5 + (X - X ^ 2 + X ^ 3) * S) * (2 - 6 * X + 4 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 6 + 2 * X ^ 7)⁻¹ with e
  have q : -C 4 * D A * X + C 12 * D A * X ^ 2 - C 4 * D A * X ^ 3 + C 4 * D A * X ^ 7 - C 12 * D A * X ^ 8 + C 4 * D A * X ^ 9 + C 4 * A - C 8 * A * X + C 20 * A * X ^ 2 - C 28 * A * X ^ 3 - C 20 * A * X ^ 4 - C 28 * A * X ^ 5 + C 24 * A * X ^ 6 - C 20 * A * X ^ 7 + C 8 * A * X ^ 8 =
      -C 8 * X ^ 3 - C 8 * X ^ 4 := mul_left_cancel₀ (a := (-1 + 3 * X - X ^ 2 + X ^ 3 - 3 * X ^ 4 + X ^ 5 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (X - X ^ 2 + X ^ 3) (A * (2 - 6 * X + 4 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 6 + 2 * X ^ 7) - (-X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d] at h
    simp only [map_ofNat, map_one]
    linear_combination h)
  have c := congrArg (coeff (k + 8)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
