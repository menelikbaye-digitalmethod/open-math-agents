import OMAStatements.S_oeis_a279014
import Mathlib
open PowerSeries OMA.S_oeis_a279014

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a279014.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3 + (1 - 4 * X + X ^ 2) * S) * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3)⁻¹ with e
  have q : C 12 * D (D A) * X + C 12 * D (D A) * X ^ 2 - C 684 * D (D A) * X ^ 3 + C 1668 * D (D A) * X ^ 4 + C 432 * D (D A) * X ^ 5 - C 236 * D A + C 1484 * D A * X - C 2540 * D A * X ^ 2 + C 1396 * D A * X ^ 3 + C 1432 * D A * X ^ 4 + C 472 * A - C 328 * A * X - C 1624 * A * X ^ 2 + C 392 * A * X ^ 3 =
      -C 636 * X ^ 2 + C 196 * X ^ 3 := mul_left_cancel₀ (a := (1 - 12 * X + 49 * X ^ 2 - 72 * X ^ 3 + 16 * X ^ 4 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1 - 4 * X + X ^ 2) (A * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) - (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (3 * X + 15 * X ^ 2 - 108 * X ^ 3) * h2 + (-59 + 189 * X + 344 * X ^ 2) * h)
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
