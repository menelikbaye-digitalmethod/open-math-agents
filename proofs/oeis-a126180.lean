import OMAStatements.S_oeis_a126180
import Mathlib
open PowerSeries OMA.S_oeis_a126180

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a126180.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4 + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S) * (2 - 12 * X + 10 * X ^ 2)⁻¹ with e
  have q : -C 1912 * D (D A) * X + C 18480 * D (D A) * X ^ 2 - C 51608 * D (D A) * X ^ 3 + C 35040 * D (D A) * X ^ 4 + C 11928 * D A - C 102228 * D A * X + C 255096 * D A * X ^ 2 - C 134220 * D A * X ^ 3 + C 53676 * A - C 308628 * A * X + C 198360 * A * X ^ 2 =
      C 72936 * X ^ 2 - C 153936 * X ^ 3 := mul_left_cancel₀ (a := (-2 + 39 * X - 304 * X ^ 2 + 1209 * X ^ 3 - 2602 * X ^ 4 + 2985 * X ^ 5 - 1700 * X ^ 6 + 375 * X ^ 7 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) (A * (2 - 12 * X + 10 * X ^ 2) - (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (478 * X - 4620 * X ^ 2 + 12902 * X ^ 3 - 8760 * X ^ 4) * h2 + (-2982 + 32727 * X - 102004 * X ^ 2 + 77355 * X ^ 3) * h)
  have c := congrArg (coeff (k + 5)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
