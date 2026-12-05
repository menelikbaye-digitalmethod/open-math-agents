import OMAStatements.S_oeis_a166290
import Mathlib
open PowerSeries OMA.S_oeis_a166290

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a166290.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6 + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4)⁻¹ with e
  have q : -C 241132 * D (D A) * X - C 241132 * D (D A) * X ^ 2 + C 2354840 * D (D A) * X ^ 3 - C 128172 * D (D A) * X ^ 4 + C 538744 * D (D A) * X ^ 5 - C 2057228 * D (D A) * X ^ 6 + C 666916 * D (D A) * X ^ 7 + C 1517352 * D A + C 188772 * D A * X - C 9077828 * D A * X ^ 2 + C 7712644 * D A * X ^ 3 + C 5034116 * D A * X ^ 4 + C 3065260 * D A * X ^ 5 - C 1452404 * D A * X ^ 6 + C 758676 * A + C 1749944 * A * X - C 3336964 * A * X ^ 2 - C 6836000 * A * X ^ 3 - C 1897492 * A * X ^ 4 + C 1570976 * A * X ^ 5 =
      C 3175824 * X ^ 3 + C 6912540 * X ^ 4 + C 1167768 * X ^ 5 + C 118572 * X ^ 6 := mul_left_cancel₀ (a := (2 - 11 * X + 14 * X ^ 2 + 27 * X ^ 4 - 41 * X ^ 5 - 16 * X ^ 6 - 36 * X ^ 7 + 21 * X ^ 8 + X ^ 9 + 8 * X ^ 10 - 6 * X ^ 11 + X ^ 12 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) (A * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) - (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-60283 * X - 60283 * X ^ 2 + 588710 * X ^ 3 - 32043 * X ^ 4 + 134686 * X ^ 5 - 514307 * X ^ 6 + 166729 * X ^ 7) * h2 + (379338 - 254222 * X - 3475117 * X ^ 2 + 953316 * X ^ 3 - 17731 * X ^ 4 + 5075740 * X ^ 5 - 2030391 * X ^ 6) * h)
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
