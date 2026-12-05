import OMAStatements.S_oeis_a190736
import Mathlib
open PowerSeries OMA.S_oeis_a190736

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a190736.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (4 - 5 * X - 2 * X ^ 2 + (-2 - X) * S) * (2 - 2 * X + 4 * X ^ 2 + 2 * X ^ 3)⁻¹ with e
  have q : C 44 * D (D A) * X - C 396 * D (D A) * X ^ 2 + C 616 * D (D A) * X ^ 3 - C 836 * D (D A) * X ^ 4 + C 176 * D (D A) * X ^ 6 - C 96 * D A + C 600 * D A * X + C 64 * D A * X ^ 2 - C 1608 * D A * X ^ 3 - C 528 * D A * X ^ 4 + C 848 * D A * X ^ 5 - C 240 * A - C 400 * A * X + C 408 * A * X ^ 2 - C 672 * A * X ^ 3 + C 496 * A * X ^ 4 =
      -C 432 - C 408 * X + C 216 * X ^ 2 := mul_left_cancel₀ (a := (2 + X : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-2 - X) (A * (2 - 2 * X + 4 * X ^ 2 + 2 * X ^ 3) - (4 - 5 * X - 2 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-11 * X) * h2 + (24) * h)
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
