import OMAStatements.S_oeis_a191782
import Mathlib
open PowerSeries OMA.S_oeis_a191782

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191782.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7 + (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) * S) * (2 - 6 * X + 4 * X ^ 2)⁻¹ with e
  have q : -C 24 * D (D A) * X ^ 2 + C 48 * D (D A) * X ^ 3 + C 72 * D (D A) * X ^ 4 - C 192 * D (D A) * X ^ 5 + C 96 * D (D A) * X ^ 6 + C 260 * D A * X - C 448 * D A * X ^ 2 - C 708 * D A * X ^ 3 + C 1648 * D A * X ^ 4 - C 752 * D A * X ^ 5 - C 636 * A + C 824 * A * X + C 2292 * A * X ^ 2 - C 4392 * A * X ^ 3 + C 1840 * A * X ^ 4 =
      C 176 * X ^ 7 + C 4 * X ^ 8 := mul_left_cancel₀ (a := (C 1 * X ^ 2 - C 5 * X ^ 3 + C 7 * X ^ 4 + C 1 * X ^ 5 - C 8 * X ^ 6 + C 4 * X ^ 7 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 2) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) (A * (2 - 6 * X + 4 * X ^ 2) - (-X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-6 * X + 18 * X ^ 2 - 12 * X ^ 3) * h2 + (65 - 213 * X + 154 * X ^ 2) * h)
  have c := congrArg (coeff (k + 11)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
