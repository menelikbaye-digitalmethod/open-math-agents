import OMAStatements.S_oeis_a119012
import Mathlib
open PowerSeries OMA.S_oeis_a119012

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a119012.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S) * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3)⁻¹ with e
  have q : C 24 * D (D (D A)) * X ^ 2 - C 84 * D (D (D A)) * X ^ 3 - C 48 * D (D (D A)) * X ^ 4 - C 112 * D (D A) * X + C 200 * D (D A) * X ^ 2 - C 88 * D (D A) * X ^ 3 + C 160 * D A - C 336 * D A * X + C 8 * D A * X ^ 2 + C 320 * A - C 8 * A * X =
      0 := mul_left_cancel₀ (a := (-8 + 132 * X - 790 * X ^ 2 + 1791 * X ^ 3 + 412 * X ^ 4 - 6161 * X ^ 5 + 754 * X ^ 6 + 9238 * X ^ 7 + 3766 * X ^ 8 - 1737 * X ^ 9 - 980 * X ^ 10 + 80 * X ^ 11 + 64 * X ^ 12 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (1 - 3 * X - 2 * X ^ 2 + X ^ 3) (A * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) - (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-12 * X ^ 2 + 120 * X ^ 3 - 327 * X ^ 4 - 51 * X ^ 5 + 738 * X ^ 6 + 381 * X ^ 7 - 72 * X ^ 8 - 48 * X ^ 9) * h3 + (56 * X - 680 * X ^ 2 + 2180 * X ^ 3 + 391 * X ^ 4 - 6396 * X ^ 5 - 3683 * X ^ 6 + 768 * X ^ 7 + 560 * X ^ 8) * h2 + (-80 + 1136 * X - 4478 * X ^ 2 - 256 * X ^ 3 + 16896 * X ^ 4 + 10508 * X ^ 5 - 2220 * X ^ 6 - 1904 * X ^ 7) * h)
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
