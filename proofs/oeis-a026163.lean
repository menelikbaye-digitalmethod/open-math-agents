import OMAStatements.S_oeis_a026163
import Mathlib
open PowerSeries OMA.S_oeis_a026163

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a026163.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5 + (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S) * (2)⁻¹ with e
  have q : -C 12 * D (D A) * X - C 12 * D (D A) * X ^ 2 + C 256 * D (D A) * X ^ 3 - C 188 * D (D A) * X ^ 4 - C 444 * D (D A) * X ^ 5 + C 196 * D A - C 288 * D A * X - C 2088 * D A * X ^ 2 + C 2460 * D A * X ^ 3 + C 3720 * D A * X ^ 4 + C 1176 * A + C 1648 * A * X - C 8400 * A * X ^ 2 - C 9720 * A * X ^ 3 =
      C 896 * X ^ 7 := mul_left_cancel₀ (a := (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) (A * (2) - (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-3 * X - 9 * X ^ 2 + 37 * X ^ 3) * h2 + (49 + 23 * X - 347 * X ^ 2) * h)
  have c := congrArg (coeff (k + 11)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
