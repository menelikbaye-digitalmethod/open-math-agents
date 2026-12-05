import OMAStatements.S_oeis_a227512

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a227512 PowerSeries

lemma c (k : ℕ) : a (k + 1) = 12 * ((k : ℤ) + 1) ^ 3 - 9 * (k + 1) / 5 - 1 := by
  have y : (0 : ℝ) ≤ k := k.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (2 * (k + 1)) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have z : x < 1 := by rw [hx, div_lt_one] <;> linarith
  have h1 := Real.sum_range_le_log_div x0.le z 5
  have h2 := Real.log_div_le_sum_range_add x0.le z 5
  have k1 : (12 * (k + 1) ^ 3 - 9 * (k + 1) / 5 - 1 / 5) *
      (2 * (x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / (1 - x ^ 2))) < 1 := by
    rw [show 1 - x ^ 2 = (3 + 8 * k + 4 * k ^ 2) / (4 * (k + 1) ^ 2) by rw [hx]; field_simp; ring, hx]
    field_simp
    rw [← sub_pos]; ring_nf; positivity
  have k2 : 1 < (12 * (k + 1) ^ 3 - 9 * (k + 1) / 5) *
      (2 * (x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)) := by
    rw [hx]; field_simp; rw [← sub_pos]; ring_nf; positivity
  have e : (2 * (k + 1) + 1) / (2 * (k + 1) - 1) = (1 + x) / (1 - x) := by
    rw [hx, ← div_div_div_cancel_right₀ (by positivity : 2 * ((k : ℝ) + 1) ≠ 0) (2 * ((k : ℝ) + 1) + 1)]
    congr 1 <;> field_simp
  have f : 1 / (k + 1) = 2 * x := by rw [hx]; field_simp
  generalize hq : 9 * ((k : ℤ) + 1) / 5 = q
  have r : (5 * q : ℝ) ≤ 9 * (k + 1) ∧ 9 * (k + 1) ≤ (5 * q + 4 : ℝ) := by norm_cast; omega
  rw [a, Int.floor_eq_iff]
  push_cast
  rw [e, f]
  have hA : (0 : ℝ) ≤ 12 * (k + 1) ^ 3 - 9 * (k + 1) / 5 - 1 / 5 := by ring_nf; positivity
  have hB : (0 : ℝ) ≤ 12 * (k + 1) ^ 3 - 9 * (k + 1) / 5 := by linarith
  norm_num [Finset.sum_range_succ] at h1 h2
  have D : 0 < Real.log ((1 + x) / (1 - x)) - 2 * x := by
    linarith [pow_pos x0 3, pow_pos x0 5, pow_pos x0 7, pow_pos x0 9]
  rw [le_div_iff₀ D, div_lt_iff₀ D]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 hB, mul_le_mul_of_nonneg_left h2 hA,
    mul_nonneg D.le (sub_nonneg.2 r.1), mul_nonneg D.le (sub_nonneg.2 r.2)]

lemma d (k : ℕ) : a (k + 6) = a (k + 1) + 180 * (k : ℤ) ^ 2 + 1260 * k + 2571 := by
  simp [c]; ring_nf; omega

lemma r (n : ℕ) (h : 9 ≤ n) : a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 5)
    - 3 * a (n - 6) + 3 * a (n - 7) - a (n - 8) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [d]
  ring

lemma g : PowerSeries.mk (fun k => a (k + 1)) * ((-1 + X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
    10 + 62 * X + 72 * X ^ 2 + 72 * X ^ 3 + 72 * X ^ 4 + 63 * X ^ 5 + 8 * X ^ 6 + X ^ 7 := by
  rw [show ((-1 + X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℤ⟦X⟧) = 1 - X ^ 1 * 3 + X ^ 2 * 3 - X ^ 3 -
      X ^ 5 + X ^ 6 * 3 - X ^ 7 * 3 + X ^ 8 by ring]
  ext n
  simp only [← map_ofNat C, mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_C, coeff_X_pow, coeff_C_mul, coeff_X]
  rcases le_or_gt 8 n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [d]
    ring
  · interval_cases n <;> simp [c]

theorem OMA.solution : type_of% @OMA.S_oeis_a227512.main :=
  ⟨fun n h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := Rat.floor_intCast_div_natCast (9 * ((k : ℤ) + 1)) 5
    push_cast at this ⊢
    rw [c, this], r, g⟩
