import OMAStatements.S_oeis_a157418
import Mathlib
open PowerSeries OMA.S_oeis_a157418

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a157418.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (2 - X - 2 * X ^ 2 + (-2 - X) * S) * (2 + 4 * X + 2 * X ^ 2)⁻¹ with e
  have q : C 28 * D (D A) * X - C 84 * D (D A) * X ^ 2 - C 224 * D (D A) * X ^ 3 - C 112 * D (D A) * X ^ 4 - C 88 * D A + C 292 * D A * X + C 200 * D A * X ^ 2 - C 96 * D A * X ^ 3 - C 308 * A + C 64 * A * X =
      -C 88 - C 256 * X := mul_left_cancel₀ (a := (2 + 5 * X + 4 * X ^ 2 + X ^ 3 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-2 - X) (A * (2 + 4 * X + 2 * X ^ 2) - (2 - X - 2 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-7 * X - 7 * X ^ 2) * h2 + (22 + 29 * X) * h)
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
