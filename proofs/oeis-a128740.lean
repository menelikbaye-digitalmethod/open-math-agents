import OMAStatements.S_oeis_a128740
import Mathlib
open PowerSeries OMA.S_oeis_a128740

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128740.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-2 * X + 15 * X ^ 2 - 29 * X ^ 3 + 21 * X ^ 4 - 5 * X ^ 5 + (2 * X - 9 * X ^ 2 + 6 * X ^ 3 - X ^ 4) * S) * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3)⁻¹ with e
  have q : C 8 * D (D (D A)) * X ^ 3 - C 52 * D (D (D A)) * X ^ 4 + C 64 * D (D (D A)) * X ^ 5 - C 20 * D (D (D A)) * X ^ 6 - C 56 * D (D A) * X ^ 2 + C 240 * D (D A) * X ^ 3 - C 160 * D (D A) * X ^ 4 + C 152 * D A * X - C 500 * D A * X ^ 2 + C 216 * D A * X ^ 3 + C 20 * D A * X ^ 4 - C 152 * A + C 560 * A * X - C 160 * A * X ^ 2 - C 40 * A * X ^ 3 =
      -C 24 * X ^ 4 := mul_left_cancel₀ (a := (-16 + 400 * X - 4168 * X ^ 2 + 23424 * X ^ 3 - 76929 * X ^ 4 + 150711 * X ^ 5 - 176421 * X ^ 6 + 125931 * X ^ 7 - 55191 * X ^ 8 + 14465 * X ^ 9 - 2075 * X ^ 10 + 125 * X ^ 11 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 * X - 9 * X ^ 2 + 6 * X ^ 3 - X ^ 4) (A * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3) - (-2 * X + 15 * X ^ 2 - 29 * X ^ 3 + 21 * X ^ 4 - 5 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-4 * X ^ 2 + 60 * X ^ 3 - 321 * X ^ 4 + 718 * X ^ 5 - 606 * X ^ 6 + 210 * X ^ 7 - 25 * X ^ 8) * h3 + (32 * X - 544 * X ^ 2 + 3268 * X ^ 3 - 8190 * X ^ 4 + 7844 * X ^ 5 - 3050 * X ^ 6 + 400 * X ^ 7) * h2 + (-76 + 1388 * X - 9161 * X ^ 2 + 25392 * X ^ 3 - 27250 * X ^ 4 + 12070 * X ^ 5 - 1775 * X ^ 6) * h)
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
