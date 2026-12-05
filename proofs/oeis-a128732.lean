import OMAStatements.S_oeis_a128732
import Mathlib
open PowerSeries OMA.S_oeis_a128732

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128732.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-1 + 5 * X + (1 - 2 * X) * S) * (4 - 22 * X + 10 * X ^ 2)⁻¹ with e
  have q : C 24 * D (D A) * X - C 156 * D (D A) * X ^ 2 + C 192 * D (D A) * X ^ 3 - C 60 * D (D A) * X ^ 4 + C 16 * D A - C 320 * D A * X + C 608 * D A * X ^ 2 - C 280 * D A * X ^ 3 - C 8 * A - C 176 * A * X =
      C 80 * X := mul_left_cancel₀ (a := (-1 + 12 * X - 45 * X ^ 2 + 50 * X ^ 3 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1 - 2 * X) (A * (4 - 22 * X + 10 * X ^ 2) - (-1 + 5 * X)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-3 * X + 15 * X ^ 2) * h2 + (-2 - 5 * X) * h)
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
