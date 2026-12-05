import OMAStatements.S_oeis_a118974
import Mathlib
open PowerSeries OMA.S_oeis_a118974

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a118974.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) * S) * (8 - 6 * X ^ 2 - 2 * X ^ 3)⁻¹ with e
  have q : C 136 * D (D (D A)) * X ^ 3 - C 612 * D (D (D A)) * X ^ 4 + C 204 * D (D (D A)) * X ^ 5 + C 272 * D (D (D A)) * X ^ 6 - C 792 * D (D A) * X ^ 2 + C 2544 * D (D A) * X ^ 3 - C 372 * D (D A) * X ^ 4 + C 456 * D (D A) * X ^ 5 + C 2064 * D A * X - C 6000 * D A * X ^ 2 + C 672 * D A * X ^ 3 - C 192 * D A * X ^ 4 - C 2064 * A + C 6720 * A * X - C 720 * A * X ^ 2 + C 48 * A * X ^ 3 =
      -C 96 * X ^ 4 - C 576 * X ^ 5 := mul_left_cancel₀ (a := (16 + 32 * X + 56 * X ^ 2 + 72 * X ^ 3 + 65 * X ^ 4 + 48 * X ^ 5 + 26 * X ^ 6 + 8 * X ^ 7 + X ^ 8 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) (A * (8 - 6 * X ^ 2 - 2 * X ^ 3) - (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-68 * X ^ 2 - 68 * X ^ 3 - 85 * X ^ 4 - 68 * X ^ 5 - 17 * X ^ 6) * h3 + (464 * X + 600 * X ^ 2 + 784 * X ^ 3 + 736 * X ^ 4 + 218 * X ^ 5) * h2 + (-1032 - 1544 * X - 2272 * X ^ 2 - 2244 * X ^ 3 - 810 * X ^ 4) * h)
  have c := congrArg (coeff (k + 6)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
