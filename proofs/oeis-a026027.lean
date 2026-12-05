import OMAStatements.S_oeis_a026027
import Mathlib
open PowerSeries OMA.S_oeis_a026027

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a026027.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (X ^ 5 - 9 * X ^ 6 + 28 * X ^ 7 - 35 * X ^ 8 + 14 * X ^ 9 + (-X ^ 5 + 7 * X ^ 6 - 16 * X ^ 7 + 13 * X ^ 8 - 2 * X ^ 9) * S) * (2)⁻¹ with e
  have q : C 52 * D (D A) * X ^ 2 + C 52 * D (D A) * X ^ 3 - C 1624 * D (D A) * X ^ 4 + C 2336 * D (D A) * X ^ 5 - C 256 * D A * X - C 4760 * D A * X ^ 2 + C 33000 * D A * X ^ 3 - C 42032 * D A * X ^ 4 + C 240 * A + C 25136 * A * X - C 166992 * A * X ^ 2 + C 210672 * A * X ^ 3 =
      C 4032 * X ^ 12 := mul_left_cancel₀ (a := (C 1 * X ^ 4 - C 7 * X ^ 5 + C 16 * X ^ 6 - C 13 * X ^ 7 + C 2 * X ^ 8 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 4) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (-X ^ 5 + 7 * X ^ 6 - 16 * X ^ 7 + 13 * X ^ 8 - 2 * X ^ 9) (A * (2) - (X ^ 5 - 9 * X ^ 6 + 28 * X ^ 7 - 35 * X ^ 8 + 14 * X ^ 9)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-13 * X - 65 * X ^ 2 + 146 * X ^ 3) * h2 + (64 + 1420 * X - 2700 * X ^ 2) * h)
  have c := congrArg (coeff (k + 15)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
