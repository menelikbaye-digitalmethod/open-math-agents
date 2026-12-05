import OMAStatements.S_oeis_a118093
import Mathlib
open PowerSeries OMA.S_oeis_a118093

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a118093.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 7 * X + 4 * X ^ 2 + (-1 + 3 * X) * S) * (8 - 56 * X - 64 * X ^ 2)⁻¹ with e
  have q : C 80 * D (D A) * X - C 1200 * D (D A) * X ^ 2 + C 3840 * D (D A) * X ^ 3 + C 5120 * D (D A) * X ^ 4 - C 192 * D A + C 1440 * D A * X - C 576 * D A * X ^ 2 + C 10752 * D A * X ^ 3 + C 2688 * A * X + C 1536 * A * X ^ 2 =
      -C 96 * X ^ 2 := mul_left_cancel₀ (a := (-1 + 3 * X : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 3 * X) (A * (8 - 56 * X - 64 * X ^ 2) - (1 - 7 * X + 4 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (5 * X) * h2 + (-12) * h)
  have c := congrArg (coeff (k + 5)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 16 * c
