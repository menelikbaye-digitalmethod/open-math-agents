import OMAStatements.S_oeis_a067299
import Mathlib
open PowerSeries OMA.S_oeis_a067299

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a067299.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (7 + 33 * X + 48 * X ^ 2 + 20 * X ^ 3 + (-3 - 15 * X - 24 * X ^ 2 - 12 * X ^ 3) * S) * (2 + 16 * X + 48 * X ^ 2 + 64 * X ^ 3 + 32 * X ^ 4)⁻¹ with e
  have q : C 204 * D (D A) * X - C 2856 * D (D A) * X ^ 2 - C 6528 * D (D A) * X ^ 3 + C 120 * D A - C 2088 * D A * X - C 26688 * D A * X ^ 2 + C 1320 * A - C 8448 * A * X =
      C 3240 := mul_left_cancel₀ (a := (1 + 13 * X + 72 * X ^ 2 + 220 * X ^ 3 + 400 * X ^ 4 + 432 * X ^ 5 + 256 * X ^ 6 + 64 * X ^ 7 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-3 - 15 * X - 24 * X ^ 2 - 12 * X ^ 3) (A * (2 + 16 * X + 48 * X ^ 2 + 64 * X ^ 3 + 32 * X ^ 4) - (7 + 33 * X + 48 * X ^ 2 + 20 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-17 * X - 34 * X ^ 2) * h2 + (-10 + 150 * X) * h)
  have c := congrArg (coeff (k + 1)) q
  rcases k with _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 12 * c
