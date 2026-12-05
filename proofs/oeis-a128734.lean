import OMAStatements.S_oeis_a128734
import Mathlib
open PowerSeries OMA.S_oeis_a128734

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128734.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-2 * X + 17 * X ^ 2 - 40 * X ^ 3 + 26 * X ^ 4 - 5 * X ^ 5 + (2 * X - 11 * X ^ 2 + 11 * X ^ 3 - 3 * X ^ 4) * S) * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3)⁻¹ with e
  have q : C 24 * D (D (D A)) * X ^ 3 - C 156 * D (D (D A)) * X ^ 4 + C 192 * D (D (D A)) * X ^ 5 - C 60 * D (D (D A)) * X ^ 6 - C 280 * D (D A) * X ^ 2 + C 1448 * D (D A) * X ^ 3 - C 1376 * D (D A) * X ^ 4 + C 280 * D (D A) * X ^ 5 + C 1040 * D A * X - C 4560 * D A * X ^ 2 + C 3776 * D A * X ^ 3 - C 560 * D A * X ^ 4 - C 1040 * A + C 5760 * A * X - C 4800 * A * X ^ 2 + C 560 * A * X ^ 3 =
      0 := mul_left_cancel₀ (a := (-16 + 432 * X - 4920 * X ^ 2 + 30720 * X ^ 3 - 114729 * X ^ 4 + 264201 * X ^ 5 - 379152 * X ^ 6 + 343482 * X ^ 7 - 196314 * X ^ 8 + 68660 * X ^ 9 - 13425 * X ^ 10 + 1125 * X ^ 11 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 * X - 11 * X ^ 2 + 11 * X ^ 3 - 3 * X ^ 4) (A * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3) - (-2 * X + 17 * X ^ 2 - 40 * X ^ 3 + 26 * X ^ 4 - 5 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-12 * X ^ 2 + 192 * X ^ 3 - 1119 * X ^ 4 + 2841 * X ^ 5 - 2994 * X ^ 6 + 1365 * X ^ 7 - 225 * X ^ 8) * h3 + (152 * X - 2636 * X ^ 2 + 16598 * X ^ 3 - 45535 * X ^ 4 + 52228 * X ^ 5 - 25945 * X ^ 6 + 4650 * X ^ 7) * h2 + (-520 + 9560 * X - 64440 * X ^ 2 + 190538 * X ^ 3 - 238045 * X ^ 4 + 129615 * X ^ 5 - 25650 * X ^ 6) * h)
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
