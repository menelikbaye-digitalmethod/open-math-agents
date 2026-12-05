import OMAStatements.S_oeis_a165540
import Mathlib
open PowerSeries OMA.S_oeis_a165540

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a165540.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3)⁻¹ with e
  have q : C 58724 * D (D A) * X + C 58724 * D (D A) * X ^ 2 - C 3555044 * D (D A) * X ^ 3 + C 13081784 * D (D A) * X ^ 4 - C 15268024 * D (D A) * X ^ 5 + C 4119648 * D (D A) * X ^ 6 + C 634368 * D A - C 10963304 * D A * X + C 54641200 * D A * X ^ 2 - C 105724896 * D A * X ^ 3 + C 77417152 * D A * X ^ 4 - C 11759280 * D A * X ^ 5 + C 2220288 * A - C 32679832 * A * X + C 106248096 * A * X ^ 2 - C 99165360 * A * X ^ 3 + C 14549184 * A * X ^ 4 =
      C 2255448 * X ^ 2 - C 27075120 * X ^ 3 + C 77677904 * X ^ 4 - C 58647384 * X ^ 5 + C 1825200 * X ^ 6 := mul_left_cancel₀ (a := (2 - 33 * X + 216 * X ^ 2 - 706 * X ^ 3 + 1181 * X ^ 4 - 904 * X ^ 5 + 208 * X ^ 6 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) (A * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) - (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (14681 * X + 58724 * X ^ 2 - 727270 * X ^ 3 + 1029912 * X ^ 4) * h2 + (158592 - 2030154 * X + 8438916 * X ^ 2 - 9634248 * X ^ 3) * h)
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
