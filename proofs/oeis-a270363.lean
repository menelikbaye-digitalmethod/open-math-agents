import OMAStatements.S_oeis_a270363
import Mathlib
open PowerSeries OMA.S_oeis_a270363

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a270363.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 4 * X - 3 * X ^ 2 + 12 * X ^ 3 + (-1 + 6 * X - X ^ 2) * S) * (2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4)⁻¹ with e
  have q : C 28 * D (D (D A)) * X ^ 2 - C 140 * D (D (D A)) * X ^ 3 + C 112 * D (D (D A)) * X ^ 4 + C 28 * D (D (D A)) * X ^ 5 - C 112 * D (D (D A)) * X ^ 6 + C 16 * D (D A) * X - C 444 * D (D A) * X ^ 2 + C 680 * D (D A) * X ^ 3 + C 268 * D (D A) * X ^ 4 - C 1352 * D (D A) * X ^ 5 - C 48 * D A + C 288 * D A * X + C 416 * D A * X ^ 2 + C 552 * D A * X ^ 3 - C 3808 * D A * X ^ 4 - C 144 * A - C 80 * A * X + C 120 * A * X ^ 2 - C 2112 * A * X ^ 3 =
      -C 96 + C 96 * X + C 504 * X ^ 2 := mul_left_cancel₀ (a := (-1 + 24 * X - 230 * X ^ 2 + 1108 * X ^ 3 - 2737 * X ^ 4 + 3020 * X ^ 5 - 816 * X ^ 6 + 64 * X ^ 7 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 6 * X - X ^ 2) (A * (2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4) - (1 - 4 * X - 3 * X ^ 2 + 12 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (7 * X ^ 2 - 98 * X ^ 3 + 455 * X ^ 4 - 728 * X ^ 5 + 112 * X ^ 6) * h3 + (4 * X + 42 * X ^ 2 - 650 * X ^ 3 + 1768 * X ^ 4 - 384 * X ^ 5) * h2 + (-12 + 228 * X - 890 * X ^ 2 + 200 * X ^ 3 + 352 * X ^ 4) * h)
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
