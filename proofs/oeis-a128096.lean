import OMAStatements.S_oeis_a128096
import Mathlib
open PowerSeries OMA.S_oeis_a128096

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128096.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5 + (-2 + 3 * X - X ^ 2 + X ^ 3) * S) * (2)⁻¹ with e
  have q : -C 8704 * D (D A) * X + C 26464 * D (D A) * X ^ 2 - C 9408 * D (D A) * X ^ 3 + C 8352 * D (D A) * X ^ 4 - C 26816 * D (D A) * X ^ 5 + C 9056 * D (D A) * X ^ 6 + C 60040 * D A - C 181764 * D A * X + C 80384 * D A * X ^ 2 - C 32636 * D A * X ^ 3 + C 156240 * D A * X ^ 4 - C 52276 * D A * X ^ 5 + C 150100 * A - C 181832 * A * X + C 98724 * A * X ^ 2 - C 285224 * A * X ^ 3 + C 80260 * A * X ^ 4 =
      C 126120 * X ^ 4 - C 31200 * X ^ 5 + C 12360 * X ^ 6 := mul_left_cancel₀ (a := (-2 + 3 * X - X ^ 2 + X ^ 3 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-2 + 3 * X - X ^ 2 + X ^ 3) (A * (2) - (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-2176 * X + 2264 * X ^ 2) * h2 + (15010 - 17597 * X) * h)
  have c := congrArg (coeff (k + 9)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
