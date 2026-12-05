import OMAStatements.S_oeis_a191309
import Mathlib
open PowerSeries OMA.S_oeis_a191309

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191309.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-1 + 2 * X + 4 * X ^ 2 - 8 * X ^ 3 + (1 - 2 * X - 2 * X ^ 2 + 4 * X ^ 3) * S) * (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4)⁻¹ with e
  have q : C 4 * D (D A) * X + C 4 * D (D A) * X ^ 2 - C 40 * D (D A) * X ^ 3 - C 16 * D (D A) * X ^ 4 + C 96 * D (D A) * X ^ 5 - C 12 * D A - C 28 * D A * X + C 24 * D A * X ^ 2 + C 64 * D A * X ^ 3 + C 192 * D A * X ^ 4 + C 24 * A + C 72 * A * X =
      0 := mul_left_cancel₀ (a := (-1 + 4 * X + 6 * X ^ 2 - 40 * X ^ 3 + 8 * X ^ 4 + 128 * X ^ 5 - 96 * X ^ 6 - 128 * X ^ 7 + 128 * X ^ 8 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1 - 2 * X - 2 * X ^ 2 + 4 * X ^ 3) (A * (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4) - (-1 + 2 * X + 4 * X ^ 2 - 8 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-X - 3 * X ^ 2 + 4 * X ^ 3 + 12 * X ^ 4) * h2 + (3 + 5 * X - 40 * X ^ 2 - 84 * X ^ 3) * h)
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
