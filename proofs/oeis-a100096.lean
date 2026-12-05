import OMAStatements.S_oeis_a100096
import Mathlib
open PowerSeries OMA.S_oeis_a100096

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a100096.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (3 * X - 6 * X ^ 2 + (X) * S) * (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3)⁻¹ with e
  have q : -C 8 * D A * X + C 4 * D A * X ^ 2 + C 72 * D A * X ^ 3 - C 16 * D A * X ^ 4 - C 160 * D A * X ^ 5 + C 8 * A + C 16 * A * X - C 80 * A * X ^ 3 - C 160 * A * X ^ 4 =
      C 12 * X ^ 2 := mul_left_cancel₀ (a := (-1 + 2 * X : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (X) (A * (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) - (3 * X - 6 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, d] at h
    simp only [map_ofNat, map_one]
    linear_combination h)
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
