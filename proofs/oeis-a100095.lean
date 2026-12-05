import OMAStatements.S_oeis_a100095
import Mathlib
open PowerSeries OMA.S_oeis_a100095

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a100095.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (X - 4 * X ^ 3 + (X ^ 2) * S) * (1 - 9 * X ^ 2 + 20 * X ^ 4)⁻¹ with e
  have q : -C 2 * D A * X - C 2 * D A * X ^ 2 + C 18 * D A * X ^ 3 + C 18 * D A * X ^ 4 - C 40 * D A * X ^ 5 - C 40 * D A * X ^ 6 + C 4 * A + C 4 * A * X - C 8 * A * X ^ 2 - C 8 * A * X ^ 3 - C 40 * A * X ^ 4 - C 40 * A * X ^ 5 =
      C 2 * X + C 2 * X ^ 2 := mul_left_cancel₀ (a := (-C 1 * X + C 4 * X ^ 3 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 1) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (X ^ 2) (A * (1 - 9 * X ^ 2 + 20 * X ^ 4) - (X - 4 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d] at h
    simp only [map_ofNat, map_one]
    linear_combination (1 + X) * h)
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 2 * c
