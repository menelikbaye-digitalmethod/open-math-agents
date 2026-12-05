import OMAStatements.S_oeis_a115256
import Mathlib
open PowerSeries OMA.S_oeis_a115256

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a115256.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (S) * (1 - 4 * X - 4 * X ^ 2 + 15 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 - 16 * X ^ 6)⁻¹ with e
  have q : C 2 * D A - C 8 * D A * X - C 8 * D A * X ^ 2 + C 30 * D A * X ^ 3 + C 8 * D A * X ^ 4 + C 8 * D A * X ^ 5 - C 32 * D A * X ^ 6 - C 4 * A - C 8 * A * X + C 42 * A * X ^ 2 + C 28 * A * X ^ 3 + C 32 * A * X ^ 4 - C 144 * A * X ^ 5 =
      0 := mul_left_cancel₀ (a := (1 - 4 * X - 4 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1) (A * (1 - 4 * X - 4 * X ^ 2 + 15 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 - 16 * X ^ 6)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d] at h
    simp only [map_ofNat, map_one]
    linear_combination h)
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 2 * c
