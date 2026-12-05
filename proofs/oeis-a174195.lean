import OMAStatements.S_oeis_a174195
import Mathlib
open PowerSeries OMA.S_oeis_a174195

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a174195.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (X ^ 2 - 7 * X ^ 3 + 4 * X ^ 4 + 49 * X ^ 5 - 72 * X ^ 6 + 16 * X ^ 7 + (-X ^ 2 + 5 * X ^ 3 + 6 * X ^ 4 - 45 * X ^ 5 + 24 * X ^ 6) * S) * (2 - 16 * X + 32 * X ^ 2)⁻¹ with e
  have q : C 16104 * D (D (D A)) * X ^ 3 + C 16104 * D (D (D A)) * X ^ 4 - C 322080 * D (D (D A)) * X ^ 5 - C 196208 * D (D A) * X ^ 2 - C 608724 * D (D A) * X ^ 3 + C 3545120 * D (D A) * X ^ 4 + C 1120192 * D A * X + C 3006296 * D A * X ^ 2 - C 15926504 * D A * X ^ 3 - C 1847968 * A - C 5227128 * A * X + C 28515528 * A * X ^ 2 =
      C 664800 * X ^ 4 + C 674936 * X ^ 5 + C 55992 * X ^ 6 + C 230304 * X ^ 7 := mul_left_cancel₀ (a := (C 1 * X - C 26 * X ^ 2 + C 269 * X ^ 3 - C 1274 * X ^ 4 + C 1202 * X ^ 5 + C 15604 * X ^ 6 - C 72311 * X ^ 7 + C 88704 * X ^ 8 + C 215712 * X ^ 9 - C 885504 * X ^ 10 + C 1200384 * X ^ 11 - C 700416 * X ^ 12 + C 147456 * X ^ 13 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 1) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (-X ^ 2 + 5 * X ^ 3 + 6 * X ^ 4 - 45 * X ^ 5 + 24 * X ^ 6) (A * (2 - 16 * X + 32 * X ^ 2) - (X ^ 2 - 7 * X ^ 3 + 4 * X ^ 4 + 49 * X ^ 5 - 72 * X ^ 6 + 16 * X ^ 7)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-4026 * X ^ 2 + 32208 * X ^ 3 + 60390 * X ^ 4 - 1058838 * X ^ 5 + 1670790 * X ^ 6 + 5990688 * X ^ 7 - 16812576 * X ^ 8 + 7729920 * X ^ 9) * h3 + (57104 * X - 494613 * X ^ 2 - 1194763 * X ^ 3 + 20525064 * X ^ 4 - 34511977 * X ^ 5 - 132250320 * X ^ 6 + 393393072 * X ^ 7 - 189436800 * X ^ 8) * h2 + (-288100 + 2845042 * X + 3555402 * X ^ 2 - 110571148 * X ^ 3 + 236084758 * X ^ 4 + 692954064 * X ^ 5 - 2421264192 * X ^ 6 + 1234701696 * X ^ 7) * h)
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
