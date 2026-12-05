import OMAStatements.S_oeis_a126323
import Mathlib
open PowerSeries OMA.S_oeis_a126323

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a126323.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S) * (2 - 12 * X + 10 * X ^ 2)⁻¹ with e
  have q : -C 4704 * D (D (D A)) * X ^ 2 - C 4704 * D (D (D A)) * X ^ 3 + C 174048 * D (D (D A)) * X ^ 4 - C 164640 * D (D (D A)) * X ^ 5 - C 1395836 * D (D A) * X + C 13326924 * D (D A) * X ^ 2 - C 35890948 * D (D A) * X ^ 3 + C 23583540 * D (D A) * X ^ 4 + C 9775896 * D A - C 88098180 * D A * X + C 236817936 * D A * X ^ 2 - C 138147060 * D A * X ^ 3 + C 73319220 * A - C 412524360 * A * X + C 273927780 * A * X ^ 2 =
      C 62773344 * X ^ 2 - C 288644688 * X ^ 3 + C 322565328 * X ^ 4 := mul_left_cancel₀ (a := (4 - 156 * X + 2753 * X ^ 2 - 29076 * X ^ 3 + 204826 * X ^ 4 - 1015320 * X ^ 5 + 3641219 * X ^ 6 - 9566376 * X ^ 7 + 18440272 * X ^ 8 - 25870476 * X ^ 9 + 25933655 * X ^ 10 - 17981700 * X ^ 11 + 8147250 * X ^ 12 - 2160000 * X ^ 13 + 253125 * X ^ 14 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) (A * (2 - 12 * X + 10 * X ^ 2) - (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-2352 * X ^ 2 + 36456 * X ^ 3 - 124656 * X ^ 4 - 971376 * X ^ 5 + 10134768 * X ^ 6 - 38586912 * X ^ 7 + 76301232 * X ^ 8 - 81273360 * X ^ 9 + 43747200 * X ^ 10 - 9261000 * X ^ 11) * h3 + (-697918 * X + 18090909 * X ^ 2 - 201207152 * X ^ 3 + 1253352372 * X ^ 4 - 4785079388 * X ^ 5 + 11508753174 * X ^ 6 - 17255790592 * X ^ 7 + 15394442820 * X ^ 8 - 7378831350 * X ^ 9 + 1446967125 * X ^ 10) * h2 + (4887948 - 135169002 * X + 1592076028 * X ^ 2 - 10435009092 * X ^ 3 + 41683539660 * X ^ 4 - 104392972368 * X ^ 5 + 162327957764 * X ^ 6 - 149674698540 * X ^ 7 + 73907749800 * X ^ 8 - 14875953750 * X ^ 9) * h)
  have c := congrArg (coeff (k + 5)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
