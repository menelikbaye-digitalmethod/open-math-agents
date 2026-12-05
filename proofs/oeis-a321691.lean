import OMAStatements.S_oeis_a321691
import Mathlib

namespace OMA.P321691

open Filter Topology

noncomputable def h (j : ℕ) : ℚ_[2] := (2 : ℚ_[2]) ^ (j + 1) / ((j : ℚ_[2]) + 1)

noncomputable def u (n : ℕ) : ℚ_[2] := ∑ k ∈ Finset.range (n + 1), 1 / ((n.choose k : ℕ) : ℚ_[2])

lemma pair (n k : ℕ) (hk : k ≤ n) :
    1 / (((n + 1).choose k : ℕ) : ℚ_[2]) + 1 / (((n + 1).choose (k + 1) : ℕ) : ℚ_[2]) =
      ((n : ℚ_[2]) + 2) / (((n : ℚ_[2]) + 1) * ((n.choose k : ℕ) : ℚ_[2])) := by
  have h1 := Nat.add_one_mul_choose_eq n k
  have h2 := Nat.choose_mul_succ_eq n k
  have hc : ((n.choose k : ℕ) : ℚ_[2]) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have hc1 : (((n + 1).choose k : ℕ) : ℚ_[2]) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc2 : (((n + 1).choose (k + 1) : ℕ) : ℚ_[2]) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have e1 : ((n.choose k : ℕ) : ℚ_[2]) * ((n : ℚ_[2]) + 1) =
      (((n + 1).choose k : ℕ) : ℚ_[2]) * (((n - k : ℕ) : ℚ_[2]) + 1) := by
    have : n + 1 - k = (n - k) + 1 := by omega
    rw [this] at h2
    exact_mod_cast h2
  have e2 : ((n : ℚ_[2]) + 1) * ((n.choose k : ℕ) : ℚ_[2]) =
      (((n + 1).choose (k + 1) : ℕ) : ℚ_[2]) * ((k : ℚ_[2]) + 1) := by
    exact_mod_cast h1
  have e3 : ((n - k : ℕ) : ℚ_[2]) = (n : ℚ_[2]) - k := by
    rw [Nat.cast_sub hk]
  rw [e3] at e1
  have hn : (n : ℚ_[2]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [div_add_div _ _ hc1 hc2, div_eq_div_iff (mul_ne_zero hc1 hc2) (mul_ne_zero hn hc)]
  linear_combination (((n + 1).choose (k + 1) : ℕ) : ℚ_[2]) * e1 +
    (((n + 1).choose k : ℕ) : ℚ_[2]) * e2

lemma u_rec (n : ℕ) : 2 * u (n + 1) - 2 = ((n : ℚ_[2]) + 2) / ((n : ℚ_[2]) + 1) * u n := by
  have hs : ∑ k ∈ Finset.range (n + 1), (1 / (((n + 1).choose k : ℕ) : ℚ_[2]) +
      1 / (((n + 1).choose (k + 1) : ℕ) : ℚ_[2])) =
      ((n : ℚ_[2]) + 2) / ((n : ℚ_[2]) + 1) * u n := by
    rw [u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pair n k (by simp at hk; omega)]
    have hn : (n : ℚ_[2]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  rw [← hs, Finset.sum_add_distrib]
  have a1 := Finset.sum_range_succ (fun k => 1 / (((n + 1).choose k : ℕ) : ℚ_[2])) (n + 1)
  have a2 := Finset.sum_range_succ' (fun k => 1 / (((n + 1).choose k : ℕ) : ℚ_[2])) (n + 1)
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, div_one] at a1 a2
  rw [u]
  linear_combination a1 + a2

lemma T_eq (n : ℕ) : ∑ j ∈ Finset.range (n + 1), h j =
    (2 : ℚ_[2]) ^ (n + 1) / ((n : ℚ_[2]) + 1) * u n := by
  induction n with
  | zero => simp [h, u]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have r := u_rec n
    have hn : (n : ℚ_[2]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : (n : ℚ_[2]) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have : u (n + 1) = 1 + ((n : ℚ_[2]) + 2) / (2 * ((n : ℚ_[2]) + 1)) * u n := by
      field_simp at r ⊢
      linear_combination r
    rw [this, h, show ((n + 1 : ℕ) : ℚ_[2]) + 1 = (n : ℚ_[2]) + 2 by push_cast; ring]
    field_simp
    ring


lemma norm_two : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  have := Padic.norm_p (p := 2)
  simpa using this

lemma inv_nat_le (c B : ℕ) (hc : c ≠ 0) (hB : 2 ^ padicValNat 2 c ≤ B) :
    ‖1 / (c : ℚ_[2])‖ ≤ B := by
  have hc' : (c : ℚ_[2]) ≠ 0 := by exact_mod_cast hc
  rw [norm_div, norm_one, Padic.norm_eq_zpow_neg_valuation hc', Padic.valuation_natCast]
  rw [zpow_neg, one_div, inv_inv, zpow_natCast]
  exact_mod_cast hB

lemma inv_succ_le (m : ℕ) : ‖1 / ((m : ℚ_[2]) + 1)‖ ≤ (m : ℝ) + 1 := by
  have := inv_nat_le (m + 1) (m + 1) (by omega)
    (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
  push_cast at this
  exact this

lemma inv_choose_le (n k : ℕ) (hk : k ≤ n) :
    ‖1 / ((n.choose k : ℕ) : ℚ_[2])‖ ≤ (n : ℝ) + 1 := by
  have hv : padicValNat 2 (n.choose k) ≤ Nat.log 2 n := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.factorization_choose_le_log
  have hl : 2 ^ Nat.log 2 n ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · exact (Nat.pow_log_le_self 2 h0.ne').trans (Nat.le_succ n)
  have := inv_nat_le (n.choose k) (n + 1) (Nat.choose_pos hk).ne'
    ((Nat.pow_le_pow_right (by norm_num) hv).trans hl)
  push_cast at this
  exact this

lemma norm_u (n : ℕ) : ‖u n‖ ≤ (n : ℝ) + 1 := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k hk
  exact inv_choose_le n k (by simp at hk; omega)

lemma norm_T (N : ℕ) : ‖∑ j ∈ Finset.range N, h j‖ ≤ (N : ℝ) ^ 2 / 2 ^ N := by
  rcases N with _ | n
  · simp
  rw [T_eq, div_eq_mul_one_div, norm_mul, norm_mul, norm_pow, norm_two]
  have h1 := inv_succ_le n
  have h2 := norm_u n
  push_cast
  calc (1 / 2 : ℝ) ^ (n + 1) * ‖1 / ((n : ℚ_[2]) + 1)‖ * ‖u n‖
      ≤ (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 1) := by gcongr
    _ = ((n : ℝ) + 1) ^ 2 / 2 ^ (n + 1) := by rw [div_pow, one_pow]; field_simp

lemma norm_h (j : ℕ) : ‖h j‖ ≤ ((j + 1 : ℕ) : ℝ) ^ 1 / 2 ^ (j + 1) := by
  rw [h, div_eq_mul_one_div, norm_mul, norm_pow, norm_two]
  have h1 := inv_succ_le j
  push_cast
  calc (1 / 2 : ℝ) ^ (j + 1) * ‖1 / ((j : ℚ_[2]) + 1)‖
      ≤ (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) := by gcongr
    _ = ((j : ℝ) + 1) ^ 1 / 2 ^ (j + 1) := by rw [div_pow, one_pow, pow_one]; field_simp

lemma h_tendsto : Tendsto h atTop (𝓝 0) := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).comp
    (tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (fun j => ?_) t
  have := norm_h j
  simpa using this

lemma h_summable : Summable h := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact h_tendsto

lemma h_tsum : ∑' j, h j = 0 := by
  have t1 := h_summable.hasSum.tendsto_sum_nat
  have t2 : Tendsto (fun N => ∑ j ∈ Finset.range N, h j) atTop (𝓝 0) :=
    squeeze_zero_norm norm_T (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ)))
  exact tendsto_nhds_unique t1 t2


open OMA.S_oeis_a321691

lemma appr_eq (z : ℤ_[2]) (r n : ℕ) (hr : r < 2 ^ n)
    (hz : z - r ∈ Ideal.span {(2 : ℤ_[2]) ^ n}) : z.appr n = r := by
  have hs := PadicInt.appr_spec n z
  have hd : (((z.appr n : ℤ) - r : ℤ) : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2]) ^ n} := by
    have := Ideal.sub_mem _ hz hs
    push_cast
    convert this using 1
    ring
  have h2 : ((2 : ℤ_[2]) ^ n) = ((2 : ℕ) : ℤ_[2]) ^ n := by norm_num
  rw [h2, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_int_le_pow_iff_dvd] at hd
  have hl : (z.appr n : ℤ) < 2 ^ n := by exact_mod_cast PadicInt.appr_lt z n
  have hr' : (r : ℤ) < 2 ^ n := by exact_mod_cast hr
  have : ((z.appr n : ℤ) - r) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_lt]
    push_cast
    constructor <;> omega
  omega

lemma appr_two (z : ℤ_[2]) (n : ℕ) : (2 * z).appr (n + 1) = 2 * z.appr n := by
  apply appr_eq
  · have := PadicInt.appr_lt z n
    rw [pow_succ]; omega
  · have hs := PadicInt.appr_spec n z
    rw [Ideal.mem_span_singleton] at hs ⊢
    obtain ⟨w, hw⟩ := hs
    refine ⟨w, ?_⟩
    push_cast
    rw [pow_succ]
    linear_combination 2 * hw

lemma h_even (j : ℕ) : (2 : ℚ_[2]) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ_[2]) = h (2 * j) := by
  rw [h]; push_cast; ring_nf

lemma h_odd (k : ℕ) : (1 - (-3 : ℚ_[2])) ^ (k + 1) / ((k : ℚ_[2]) + 1) = 2 * h (2 * k + 1) := by
  rw [h]
  have hk : (k : ℚ_[2]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast
  have : (2 : ℚ_[2]) * k + 1 + 1 = 2 * ((k : ℚ_[2]) + 1) := by ring
  rw [this]
  norm_num
  field_simp
  rw [show (4 : ℚ_[2]) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

lemma log_eq : logNeg3 = 2 * arctanh2 := by
  have he : Summable fun k => h (2 * k) :=
    h_summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable fun k => h (2 * k + 1) :=
    h_summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hs := tsum_even_add_odd he ho
  rw [h_tsum] at hs
  rw [logNeg3, arctanh2]
  simp_rw [h_odd, h_even]
  rw [tsum_mul_left]
  linear_combination (-2 : ℚ_[2]) * hs

lemma norm_arctanh2 : ‖arctanh2‖ ≤ 1 := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one
  intro j
  have hc : ‖((2 * j + 1 : ℕ) : ℚ_[2])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_two_left).2 (by simp)
  rw [norm_div, hc, norm_pow, norm_two, div_one]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma appr_two' (x y : ℤ_[2]) (m : ℕ) (hxy : (x : ℚ_[2]) = 2 * (y : ℚ_[2])) :
    x.appr (m + 1) = 2 * y.appr m := by
  have : x = 2 * y := PadicInt.ext (by rw [PadicInt.coe_mul, hxy]; rfl)
  rw [this, appr_two]

theorem solution_aux : ∀ n : ℕ, 1 ≤ n → a n = 2 * a309753 (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hy := norm_arctanh2
  have hx : ‖logNeg3‖ ≤ 1 := by
    rw [log_eq, norm_mul, norm_two]; nlinarith [norm_nonneg arctanh2]
  simp only [a, a309753, approx, dif_pos hx, dif_pos hy, Nat.add_sub_cancel]
  exact appr_two' (⟨logNeg3, hx⟩ : ℤ_[2]) (⟨arctanh2, hy⟩ : ℤ_[2]) m log_eq

end OMA.P321691

theorem OMA.solution : type_of% @OMA.S_oeis_a321691.main := OMA.P321691.solution_aux
