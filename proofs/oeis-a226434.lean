import OMAStatements.S_oeis_a226434
import Mathlib
open PowerSeries OMA.S_oeis_a226434

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a226434.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5 + (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S) * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3)⁻¹ with e
  have q : C 380 * D (D A) * X + C 380 * D (D A) * X ^ 2 - C 25612 * D (D A) * X ^ 3 + C 86260 * D (D A) * X ^ 4 - C 40736 * D (D A) * X ^ 5 - C 79040 * D (D A) * X ^ 6 + C 58368 * D (D A) * X ^ 7 + C 1768 * D A - C 66064 * D A * X + C 472368 * D A * X ^ 2 - C 1160752 * D A * X ^ 3 + C 907336 * D A * X ^ 4 - C 197664 * D A * X ^ 5 + C 43008 * D A * X ^ 6 + C 7072 * A - C 240264 * A * X + C 1052712 * A * X ^ 2 - C 1108672 * A * X ^ 3 + C 763296 * A * X ^ 4 - C 326400 * A * X ^ 5 =
      C 11632 * X ^ 3 - C 203304 * X ^ 4 + C 615000 * X ^ 5 - C 457856 * X ^ 6 + C 123648 * X ^ 7 := mul_left_cancel₀ (a := (1 - 12 * X + 52 * X ^ 2 - 98 * X ^ 3 + 81 * X ^ 4 - 40 * X ^ 5 + 16 * X ^ 6 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) (A * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3) - (-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (95 * X + 665 * X ^ 2 - 3268 * X ^ 3 - 3648 * X ^ 4) * h2 + (442 - 12534 * X + 44420 * X ^ 2 + 21024 * X ^ 3) * h)
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
