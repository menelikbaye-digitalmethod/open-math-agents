import OMAStatements.S_oeis_a210064
import Mathlib
open PowerSeries OMA.S_oeis_a210064

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a210064.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 11 * X + 40 * X ^ 2 - 48 * X ^ 3 + (-1 + 9 * X - 24 * X ^ 2 + 16 * X ^ 3) * S) * (2 - 32 * X + 192 * X ^ 2 - 512 * X ^ 3 + 512 * X ^ 4)⁻¹ with e
  have q : C 4 * D (D A) * X - C 32 * D (D A) * X ^ 2 + C 64 * D (D A) * X ^ 3 - C 8 * D A - C 8 * D A * X + C 160 * D A * X ^ 2 + C 40 * A + C 32 * A * X =
      0 := mul_left_cancel₀ (a := (-1 + 25 * X - 264 * X ^ 2 + 1520 * X ^ 3 - 5120 * X ^ 4 + 9984 * X ^ 5 - 10240 * X ^ 6 + 4096 * X ^ 7 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 9 * X - 24 * X ^ 2 + 16 * X ^ 3) (A * (2 - 32 * X + 192 * X ^ 2 - 512 * X ^ 3 + 512 * X ^ 4) - (1 - 11 * X + 40 * X ^ 2 - 48 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (X - 4 * X ^ 2) * h2 + (-2 + 24 * X) * h)
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
