import OMAStatements.S_oeis_a126322
import Mathlib
open PowerSeries OMA.S_oeis_a126322

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a126322.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 + (-1 + 3 * X - 9 * X ^ 2) * S) * (18)⁻¹ with e
  have q : C 900 * D (D (D A)) * X ^ 2 - C 5400 * D (D (D A)) * X ^ 3 + C 8100 * D (D (D A)) * X ^ 4 - C 32400 * D (D (D A)) * X ^ 6 + C 3780 * D (D A) * X - C 30780 * D (D A) * X ^ 2 + C 58320 * D (D A) * X ^ 3 - C 330480 * D (D A) * X ^ 5 + C 24192 * D A - C 128952 * D A * X + C 110808 * D A * X ^ 2 - C 618192 * D A * X ^ 4 + C 145152 * A - C 909792 * A * X + C 1061424 * A * X ^ 2 + C 7216128 * A * X ^ 3 =
      C 163728 * X ^ 3 - C 869616 * X ^ 4 + C 3726648 * X ^ 5 - C 4776408 * X ^ 6 := mul_left_cancel₀ (a := (1 - 6 * X + 27 * X ^ 2 - 54 * X ^ 3 + 81 * X ^ 4 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-1 + 3 * X - 9 * X ^ 2) (A * (18) - (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-25 * X ^ 2 + 75 * X ^ 3 - 225 * X ^ 4) * h3 + (-105 * X + 240 * X ^ 2 - 495 * X ^ 3) * h2 + (-672 + 1251 * X - 5553 * X ^ 2) * h)
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 36 * c
