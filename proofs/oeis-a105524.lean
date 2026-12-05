import OMAStatements.S_oeis_a105524
import Mathlib
open PowerSeries OMA.S_oeis_a105524

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a105524.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (2 * X ^ 2 + 4 * X ^ 3 + 7 * X ^ 4 - 10 * X ^ 5 - 4 * X ^ 6 + 4 * X ^ 7 + (-2 * X ^ 2 - 4 * X ^ 3 + 5 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 6) * S) * (8 - 8 * X ^ 2 + 2 * X ^ 4)⁻¹ with e
  have q : C 104 * D (D (D A)) * X ^ 3 + C 364 * D (D (D A)) * X ^ 5 - C 208 * D (D (D A)) * X ^ 7 - C 1008 * D (D A) * X ^ 2 - C 2592 * D (D A) * X ^ 4 + C 144 * D (D A) * X ^ 6 + C 3840 * D A * X + C 96 * D A * X ^ 2 + C 7656 * D A * X ^ 3 - C 48 * D A * X ^ 4 + C 384 * D A * X ^ 5 - C 5664 * A - C 1056 * A * X - C 8640 * A * X ^ 2 + C 432 * A * X ^ 3 - C 768 * A * X ^ 4 =
      C 96 * X ^ 4 + C 96 * X ^ 5 := mul_left_cancel₀ (a := (C 16 * X + C 64 * X ^ 2 - C 32 * X ^ 3 - C 256 * X ^ 4 + C 88 * X ^ 5 + C 352 * X ^ 6 - C 136 * X ^ 7 - C 224 * X ^ 8 + C 97 * X ^ 9 + C 68 * X ^ 10 - C 32 * X ^ 11 - C 8 * X ^ 12 + C 4 * X ^ 13 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 1) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (-2 * X ^ 2 - 4 * X ^ 3 + 5 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 6) (A * (8 - 8 * X ^ 2 + 2 * X ^ 4) - (2 * X ^ 2 + 4 * X ^ 3 + 7 * X ^ 4 - 10 * X ^ 5 - 4 * X ^ 6 + 4 * X ^ 7)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-52 * X ^ 2 - 104 * X ^ 3 + 156 * X ^ 4 + 104 * X ^ 5 - 117 * X ^ 6 - 26 * X ^ 7 + 26 * X ^ 8) * h3 + (608 * X + 1320 * X ^ 2 - 2240 * X ^ 3 - 1736 * X ^ 4 + 2096 * X ^ 5 + 538 * X ^ 6 - 564 * X ^ 7) * h2 + (-2024 - 4512 * X + 8608 * X ^ 2 + 6944 * X ^ 3 - 9486 * X ^ 4 - 2968 * X ^ 5 + 3312 * X ^ 6) * h)
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
