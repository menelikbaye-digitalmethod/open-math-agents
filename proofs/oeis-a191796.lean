import OMAStatements.S_oeis_a191796
import Mathlib
open PowerSeries OMA.S_oeis_a191796

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191796.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S) * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3)⁻¹ with e
  have q : -C 10108 * D (D (D A)) * X ^ 2 - C 10108 * D (D (D A)) * X ^ 3 + C 101080 * D (D (D A)) * X ^ 4 + C 40432 * D (D (D A)) * X ^ 5 - C 242592 * D (D (D A)) * X ^ 6 - C 73960 * D (D A) * X + C 241676 * D (D A) * X ^ 2 + C 613728 * D (D A) * X ^ 3 - C 764544 * D (D A) * X ^ 4 - C 1675872 * D (D A) * X ^ 5 + C 586240 * D A - C 662320 * D A * X - C 2705856 * D A * X ^ 2 + C 193920 * D A * X ^ 3 + C 2311104 * D A * X ^ 4 - C 1172480 * A + C 2645040 * A * X + C 881088 * A * X ^ 2 - C 1270464 * A * X ^ 3 =
      C 845520 * X ^ 4 := mul_left_cancel₀ (a := (-1 + 22 * X ^ 2 + 2 * X ^ 3 - 201 * X ^ 4 - 34 * X ^ 5 + 979 * X ^ 6 + 224 * X ^ 7 - 2708 * X ^ 8 - 704 * X ^ 9 + 4176 * X ^ 10 + 1024 * X ^ 11 - 3264 * X ^ 12 - 512 * X ^ 13 + 1024 * X ^ 14 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) (A * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) - (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-2527 * X ^ 2 - 7581 * X ^ 3 + 32851 * X ^ 4 + 101080 * X ^ 5 - 144039 * X ^ 6 - 475076 * X ^ 7 + 222376 * X ^ 8 + 889504 * X ^ 9 - 40432 * X ^ 10 - 485184 * X ^ 11) * h3 + (-18490 * X + 8277 * X ^ 2 + 174668 * X ^ 3 - 293798 * X ^ 4 - 533940 * X ^ 5 + 2269220 * X ^ 6 + 742192 * X ^ 7 - 6008640 * X ^ 8 - 871040 * X ^ 9 + 4411200 * X ^ 10) * h2 + (146560 + 53580 * X - 2260414 * X ^ 2 - 1080124 * X ^ 3 + 11258990 * X ^ 4 + 4656924 * X ^ 5 - 20734472 * X ^ 6 - 2739168 * X ^ 7 + 10911552 * X ^ 8 - 6848832 * X ^ 9) * h)
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
