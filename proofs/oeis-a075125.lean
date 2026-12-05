import OMAStatements.S_oeis_a075125
import Mathlib
open PowerSeries OMA.S_oeis_a075125

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a075125.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6 + (-X ^ 2 - X ^ 3 + X ^ 4) * S) * (2)⁻¹ with e
  have q : -C 16 * D (D (D A)) * X ^ 3 + C 32 * D (D (D A)) * X ^ 4 + C 16 * D (D (D A)) * X ^ 5 + C 32 * D (D (D A)) * X ^ 6 - C 16 * D (D (D A)) * X ^ 7 + C 144 * D (D A) * X ^ 2 - C 240 * D (D A) * X ^ 3 - C 96 * D (D A) * X ^ 4 - C 144 * D (D A) * X ^ 5 + C 48 * D (D A) * X ^ 6 - C 540 * D A * X + C 816 * D A * X ^ 2 + C 372 * D A * X ^ 3 + C 240 * D A * X ^ 4 + C 84 * D A * X ^ 5 + C 792 * A - C 1152 * A * X - C 624 * A * X ^ 2 - C 168 * A * X ^ 3 - C 24 * A * X ^ 4 =
      -C 24 * X ^ 4 := mul_left_cancel₀ (a := (C 1 * X + C 2 * X ^ 2 - C 1 * X ^ 3 - C 2 * X ^ 4 + C 1 * X ^ 5 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 1) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (-X ^ 2 - X ^ 3 + X ^ 4) (A * (2) - (X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (4 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4) * h3 + (-44 * X - 48 * X ^ 2 + 52 * X ^ 3) * h2 + (143 + 165 * X - 195 * X ^ 2) * h)
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
