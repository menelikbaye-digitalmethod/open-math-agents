import OMAStatements.S_oeis_a116881
import Mathlib
open PowerSeries OMA.S_oeis_a116881

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a116881.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 10 * X + 16 * X ^ 2 + (1 + 10 * X) * S) * (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3)⁻¹ with e
  have q : C 12 * D (D A) * X - C 84 * D (D A) * X ^ 2 - C 96 * D (D A) * X ^ 3 - C 4 * D A - C 80 * D A * X - C 400 * D A * X ^ 2 + C 48 * A - C 240 * A * X =
      C 32 := mul_left_cancel₀ (a := (1 - 4 * X - 107 * X ^ 2 + 442 * X ^ 3 + 1184 * X ^ 4 + 640 * X ^ 5 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1 + 10 * X) (A * (2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3) - (1 - 10 * X + 16 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (3 * X - 21 * X ^ 2 - 24 * X ^ 3) * h2 + (-1 + 28 * X + 56 * X ^ 2) * h)
  have c := congrArg (coeff (k + 1)) q
  rcases k with _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
