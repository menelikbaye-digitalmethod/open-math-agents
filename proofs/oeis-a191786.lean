import OMAStatements.S_oeis_a191786
import Mathlib
open PowerSeries OMA.S_oeis_a191786

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191786.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (1 + X + X ^ 2) * S) * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3)⁻¹ with e
  have q : -C 52 * D (D A) * X - C 52 * D (D A) * X ^ 2 + C 260 * D (D A) * X ^ 3 + C 260 * D (D A) * X ^ 4 - C 52 * D (D A) * X ^ 5 - C 156 * D (D A) * X ^ 6 - C 676 * D (D A) * X ^ 7 - C 468 * D (D A) * X ^ 8 - C 312 * D (D A) * X ^ 9 + C 384 * D A + C 232 * D A * X - C 1144 * D A * X ^ 2 - C 528 * D A * X ^ 3 - C 80 * D A * X ^ 4 - C 360 * D A * X ^ 5 + C 72 * D A * X ^ 6 - C 432 * D A * X ^ 7 - C 960 * D A * X ^ 8 - C 768 * A - C 920 * A * X + C 1152 * A * X ^ 2 + C 2352 * A * X ^ 3 - C 624 * A * X ^ 4 - C 504 * A * X ^ 5 + C 432 * A * X ^ 6 + C 960 * A * X ^ 7 =
      C 840 * X ^ 2 + C 528 * X ^ 3 - C 1496 * X ^ 4 - C 1056 * X ^ 5 + C 1224 * X ^ 6 + C 1712 * X ^ 7 + C 1368 * X ^ 8 + C 1584 * X ^ 9 := mul_left_cancel₀ (a := (1 + X + X ^ 2 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1 + X + X ^ 2) (A * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) - (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-13 * X - 26 * X ^ 2) * h2 + (96 + 128 * X) * h)
  have c := congrArg (coeff (k + 10)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
