import OMAReductions.R_oeis_a194362_R1

namespace OMA.A194362H2

theorem lt_rpow_of_pow_lt {a b u v : ℕ} (hv : 0 < v) (h : a ^ v < b ^ u) :
    (a : ℝ) < (b : ℝ) ^ ((u : ℝ) / v) := by
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have key : ((b : ℝ) ^ ((u : ℝ) / v)) ^ v = (b : ℝ) ^ u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, div_mul_cancel₀, Real.rpow_natCast]
    exact_mod_cast hv.ne'
  have h' : (a : ℝ) ^ v < ((b : ℝ) ^ ((u : ℝ) / v)) ^ v := by
    rw [key]; exact_mod_cast h
  exact lt_of_pow_lt_pow_left₀ v (Real.rpow_nonneg hb _) h'

theorem rpow_lt_of_pow_lt {m q u v : ℕ} (hv : 0 < v) (h : m ^ u < q ^ v) :
    (m : ℝ) ^ ((u : ℝ) / v) < q := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have key : ((m : ℝ) ^ ((u : ℝ) / v)) ^ v = (m : ℝ) ^ u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm, div_mul_cancel₀, Real.rpow_natCast]
    exact_mod_cast hv.ne'
  have h' : ((m : ℝ) ^ ((u : ℝ) / v)) ^ v < (q : ℝ) ^ v := by
    rw [key]; exact_mod_cast h
  exact lt_of_pow_lt_pow_left₀ v (Nat.cast_nonneg q) h'

/-- If `p0 < n ^ x` and `(n + 1) ^ x < q0` and there is no prime strictly between `p0` and `q0`,
then `x` is not a good exponent. -/
theorem not_good_of_window (x : ℝ) (n p0 q0 : ℕ) (hn : 1 ≤ n)
    (hlow : (p0 : ℝ) < (n : ℝ) ^ x) (hup : ((n : ℝ) + 1) ^ x < q0)
    (gap : ∀ p, p0 < p → p < q0 → ¬ p.Prime)
    (hx : x ∈ OMA.S_oeis_a194362.goodExponents) : False := by
  obtain ⟨p, hp, h1, h2⟩ := hx n hn
  have A : (p0 : ℝ) < p := lt_of_lt_of_le hlow h1
  have B : (p : ℝ) < q0 := lt_of_le_of_lt h2 hup
  exact gap p (by exact_mod_cast A) (by exact_mod_cast B) hp

theorem low_bound (x : ℝ) (n p0 u v : ℕ) (hn : 1 ≤ n) (hv : 0 < v)
    (hx : (u : ℝ) / v ≤ x) (c : p0 ^ v < n ^ u) : (p0 : ℝ) < (n : ℝ) ^ x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact lt_of_lt_of_le (lt_rpow_of_pow_lt hv c) (Real.rpow_le_rpow_of_exponent_le hn' hx)

theorem up_bound (x : ℝ) (n q0 u v : ℕ) (hv : 0 < v)
    (hx : x ≤ (u : ℝ) / v) (c : (n + 1) ^ u < q0 ^ v) : ((n : ℝ) + 1) ^ x < q0 := by
  have hn' : (1:ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h := rpow_lt_of_pow_lt hv c
  push_cast at h
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn' hx) h

/-- One window of the cover: `x ∈ [u1/v1, u2/v2]` is not good. -/
theorem window (x : ℝ) (n p0 q0 u1 v1 u2 v2 : ℕ) (hn : 1 ≤ n) (hv1 : 0 < v1) (hv2 : 0 < v2)
    (c1 : p0 ^ v1 < n ^ u1) (c2 : (n + 1) ^ u2 < q0 ^ v2)
    (gap : ∀ p, p0 < p → p < q0 → ¬ p.Prime)
    (hx1 : (u1 : ℝ) / v1 ≤ x) (hx2 : x ≤ (u2 : ℝ) / v2)
    (hx : x ∈ OMA.S_oeis_a194362.goodExponents) : False :=
  not_good_of_window x n p0 q0 hn (low_bound x n p0 u1 v1 hn hv1 hx1 c1)
    (up_bound x n q0 u2 v2 hv2 hx2 c2) gap hx

theorem rpow_K : (95 : ℝ) ^ (Real.log 1151 / Real.log 95) = 1151 := by
  have h95 : (0:ℝ) < 95 := by norm_num
  have hl : Real.log 95 ≠ 0 := by
    have : (0:ℝ) < Real.log 95 := Real.log_pos (by norm_num)
    exact this.ne'
  rw [Real.rpow_def_of_pos h95, mul_div_cancel₀ _ hl, Real.exp_log (by norm_num)]

theorem gap_1129 : ∀ p, 1129 < p → p < 1151 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

theorem gap_1327 : ∀ p, 1327 < p → p < 1361 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

theorem gap_211 : ∀ p, 211 < p → p < 223 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

theorem gap_113 : ∀ p, 113 < p → p < 127 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

theorem gap_23 : ∀ p, 23 < p → p < 29 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

theorem gap_31 : ∀ p, 31 < p → p < 37 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

theorem gap_7 : ∀ p, 7 < p → p < 11 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

theorem gap_13 : ∀ p, 13 < p → p < 17 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

end OMA.A194362H2

open OMA.A194362H2

theorem OMA.solution : OMA.R_oeis_a194362_R1.H2 := by
  intro x hx
  by_contra hlt
  push Not at hlt
  rcases lt_or_ge x 1 with h0 | h0
  · obtain ⟨p, hp, -, h2⟩ := hx 1 le_rfl
    have h3 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [h3] at h2
    have h4 : (2 : ℝ) ^ x < 2 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) h0
      rwa [Real.rpow_one] at this
    have h5 : (p : ℝ) < 2 := lt_of_le_of_lt h2 h4
    have h6 : p < 2 := by exact_mod_cast h5
    exact absurd hp.two_le (by omega)
  rcases le_or_gt x (12/11) with h1' | h1
  · exact window x 8 7 11 1 1 12 11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_7 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (11/9) with h2' | h2
  · exact window x 6 7 11 12 11 11 9 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_7 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (4/3) with h3' | h3
  · exact window x 5 7 11 11 9 4 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_7 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (79/58) with h4' | h4
  · exact window x 7 13 17 4 3 79 58 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_13 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (66/47) with h5' | h5
  · exact window x 10 23 29 79 58 66 47 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_23 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (61/41) with h6' | h6
  · exact window x 4 7 11 66 47 61 41 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_7 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (3/2) with h7' | h7
  · exact window x 24 113 127 61 41 3 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_113 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (131/87) with h8' | h8
  · exact window x 10 31 37 3 2 131 87 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_31 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (86/57) with h9' | h9
  · exact window x 35 211 223 131 87 86 57 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_211 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (26/17) with h10' | h10
  · exact window x 8 23 29 86 57 26 17 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_23 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (122/79) with h11' | h11
  · exact window x 22 113 127 26 17 122 79 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_113 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (17/11) with h12' | h12
  · exact window x 32 211 223 122 79 17 11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_211 (by push_cast; linarith) (by push_cast; linarith) hx
  rcases le_or_gt x (82/53) with h13' | h13
  · exact window x 105 1327 1361 17 11 82 53 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) gap_1327 (by push_cast; linarith) (by push_cast; linarith) hx
  have hup : (((94 : ℕ) : ℝ) + 1) ^ x < ((1151 : ℕ) : ℝ) := by
    have e1 : ((94 : ℕ) : ℝ) + 1 = 95 := by norm_num
    have e2 : ((1151 : ℕ) : ℝ) = 1151 := by norm_num
    rw [e1, e2, ← rpow_K]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  exact not_good_of_window x 94 1129 1151 (by norm_num)
    (low_bound x 94 1129 82 53 (by norm_num) (by norm_num) (by push_cast; linarith) (by norm_num))
    hup gap_1129 hx
