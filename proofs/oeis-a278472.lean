import OMAStatements.S_oeis_a278472
import Mathlib
open PowerSeries OMA.S_oeis_a278472

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a278472.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 5 * X + 4 * X ^ 2 + (-1 + 3 * X + 2 * X ^ 2) * S) * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3)⁻¹ with e
  have q : C 4 * D (D (D A)) * X ^ 2 - C 32 * D (D (D A)) * X ^ 3 + C 60 * D (D (D A)) * X ^ 4 + C 16 * D (D (D A)) * X ^ 5 - C 20 * D (D A) * X + C 72 * D (D A) * X ^ 2 + C 28 * D (D A) * X ^ 3 + C 56 * D (D A) * X ^ 4 + C 24 * D A + C 24 * D A * X - C 128 * D A * X ^ 2 - C 24 * D A * X ^ 3 - C 72 * A + C 56 * A * X - C 24 * A * X ^ 2 =
      C 8 * X := mul_left_cancel₀ (a := (-1 + 18 * X - 125 * X ^ 2 + 400 * X ^ 3 - 484 * X ^ 4 - 208 * X ^ 5 + 576 * X ^ 6 + 256 * X ^ 7 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 3 * X + 2 * X ^ 2) (A * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) - (1 - 5 * X + 4 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (X ^ 2 - 11 * X ^ 3 + 38 * X ^ 4 - 32 * X ^ 5 - 32 * X ^ 6) * h3 + (-5 * X + 66 * X ^ 2 - 266 * X ^ 3 + 256 * X ^ 4 + 288 * X ^ 5) * h2 + (6 - 102 * X + 526 * X ^ 2 - 664 * X ^ 3 - 704 * X ^ 4) * h)
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
