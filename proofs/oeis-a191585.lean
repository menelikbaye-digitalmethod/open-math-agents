import OMAStatements.S_oeis_a191585
import Mathlib
open PowerSeries OMA.S_oeis_a191585

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191585.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (2 - 11 * X + 12 * X ^ 2 + (2 - 9 * X) * S) * (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3)⁻¹ with e
  have q : C 8 * D (D A) * X - C 56 * D (D A) * X ^ 2 + C 60 * D (D A) * X ^ 3 + C 144 * D (D A) * X ^ 4 + C 32 * D A - C 320 * D A * X + C 432 * D A * X ^ 2 + C 1368 * D A * X ^ 3 - C 16 * A - C 72 * A * X + C 1512 * A * X ^ 2 =
      C 16 + C 72 * X := mul_left_cancel₀ (a := (-2 + 25 * X - 104 * X ^ 2 + 144 * X ^ 3 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 - 9 * X) (A * (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3) - (2 - 11 * X + 12 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-X + 4 * X ^ 2) * h2 + (-4 + 12 * X) * h)
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
