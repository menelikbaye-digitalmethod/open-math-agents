import OMAStatements.S_oeis_a268399
import Mathlib
open PowerSeries OMA.S_oeis_a268399

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a268399.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5 + (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S) * (2)⁻¹ with e
  have q : -C 2564 * D (D A) * X - C 2564 * D (D A) * X ^ 2 - C 16268 * D (D A) * X ^ 3 + C 270192 * D (D A) * X ^ 4 + C 23732 * D A - C 4160 * D A * X + C 25740 * D A * X ^ 2 - C 1235544 * D A * X ^ 3 + C 94928 * A + C 320736 * A * X + C 1304424 * A * X ^ 2 =
      C 818104 * X ^ 6 + C 2652720 * X ^ 7 := mul_left_cancel₀ (a := (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) (A * (2) - (1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-641 * X - 3205 * X ^ 2 - 16887 * X ^ 3) * h2 + (5933 + 21410 * X + 85665 * X ^ 2) * h)
  have c := congrArg (coeff (k + 9)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
