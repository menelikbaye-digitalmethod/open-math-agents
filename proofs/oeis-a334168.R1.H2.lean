import OMAReductions.R_oeis_a334168_R1

namespace OeisA334168H2

private noncomputable def atanhSum (x : ℝ) (N : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private def atanhSumQ (x : ℚ) (N : ℕ) : ℚ :=
  2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℚ)

private def atanhErrQ (x : ℚ) (N : ℕ) : ℚ :=
  2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℚ) * (1 - x ^ 2))

private lemma atanhSumQ_cast (x : ℚ) (N : ℕ) :
    ((atanhSumQ x N : ℚ) : ℝ) = atanhSum (x : ℝ) N := by
  unfold atanhSumQ atanhSum
  push_cast
  rfl

private lemma atanhErrQ_cast (x : ℚ) (N : ℕ) :
    ((atanhErrQ x N : ℚ) : ℝ) =
      2 * (x : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - (x : ℝ) ^ 2)) := by
  unfold atanhErrQ
  push_cast
  rfl

private lemma geom_even_sum (t : ℝ) (N : ℕ) :
    (1 - t ^ 2) * ∑ k ∈ Finset.range N, t ^ (2 * k) = 1 - t ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma hasDerivAt_atanhSum (t : ℝ) (N : ℕ) :
    HasDerivAt (fun u => atanhSum u N) (2 * ∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
  unfold atanhSum
  have hsum : HasDerivAt (fun u => ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hpow : HasDerivAt (fun u : ℝ => u ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
      simpa using hasDerivAt_pow (2 * k + 1) t
    have hdiv := hpow.div_const (2 * (k : ℝ) + 1)
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have heq : (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) / (2 * (k : ℝ) + 1) = t ^ (2 * k) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_iff hne]
      ring
    exact heq ▸ hdiv
  simpa using hsum.const_mul 2

private lemma hasDerivAt_log_ratio (t : ℝ) (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
    HasDerivAt (fun u => Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - t ^ 2)) t := by
  have d1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have d2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hl1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t :=
    d1.log h1.ne'
  have hl2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t :=
    d2.log h2.ne'
  have hne1 : 1 + t ≠ 0 := h1.ne'
  have hne2 : 1 - t ≠ 0 := h2.ne'
  have hne3 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have heq : 1 / (1 + t) - (-1) / (1 - t) = 2 / (1 - t ^ 2) := by
    rw [div_sub_div _ _ hne1 hne2, div_eq_div_iff (mul_ne_zero hne1 hne2) hne3]
    ring
  exact heq ▸ (hl1.sub hl2)

private lemma atanh_log_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    atanhSum x N ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      atanhSum x N + 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - atanhSum t N
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2, hx1]
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    have hd := (hasDerivAt_log_ratio t h1 h2).sub (hasDerivAt_atanhSum t N)
    have heq : 2 / (1 - t ^ 2) - 2 * ∑ k ∈ Finset.range N, t ^ (2 * k) =
        2 * t ^ (2 * N) / (1 - t ^ 2) := by
      symm
      rw [div_eq_iff h12]
      calc 2 * t ^ (2 * N)
          = 2 - 2 * (1 - t ^ (2 * N)) := by ring
        _ = 2 - 2 * ((1 - t ^ 2) * ∑ k ∈ Finset.range N, t ^ (2 * k)) := by rw [geom_even_sum]
        _ = (2 / (1 - t ^ 2) - 2 * ∑ k ∈ Finset.range N, t ^ (2 * k)) * (1 - t ^ 2) := by
            rw [sub_mul (2 / (1 - t ^ 2)), div_mul_cancel₀ _ h12]; ring
    exact show HasDerivAt f _ t from heq ▸ hd
  have hf_cont : ContinuousOn f (Set.Icc 0 x) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := by
    intro t ht
    exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hf_cont hf_diff
    intro t ht
    have ht' : t ∈ Set.Icc 0 x := interior_subset ht
    rw [(hf_deriv t ht').deriv]
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hx1]
    have hnum : 0 ≤ 2 * t ^ (2 * N) := mul_nonneg (by norm_num) (pow_nonneg ht'.1 _)
    exact div_nonneg hnum hpos.le
  have hf0 : f 0 = 0 := by
    simp [f, atanhSum]
  have hlog_eq : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) := by
    rw [Real.log_div (by linarith) (by linarith)]
  have hlo : 0 ≤ f x := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  let g : ℝ → ℝ := fun t =>
    2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) - f t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have hpow : HasDerivAt (fun u : ℝ => u ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
      simpa using hasDerivAt_pow (2 * N + 1) t
    have hterm : HasDerivAt (fun u : ℝ => 2 * u ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)))
        (2 * t ^ (2 * N) / (1 - x ^ 2)) t := by
      have hd := (hpow.const_mul 2).div_const ((2 * N + 1 : ℝ) * (1 - x ^ 2))
      have hne1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx0, hx1]
      have heq : 2 * (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) / ((2 * (N : ℝ) + 1) * (1 - x ^ 2)) =
          2 * t ^ (2 * N) / (1 - x ^ 2) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [div_eq_div_iff (mul_ne_zero hne1 hne2) hne2]
        ring
      exact heq ▸ hd
    exact hterm.sub (hf_deriv t ht)
  have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 x)) := by
    intro t ht
    exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hg_cont hg_diff
    intro t ht
    have ht' : t ∈ Set.Icc 0 x := interior_subset ht
    rw [(hg_deriv t ht').deriv]
    have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx0, hx1]
    have ht2 : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
    have hnum : 0 ≤ 2 * t ^ (2 * N) := mul_nonneg (by norm_num) (pow_nonneg ht'.1 _)
    have hdiv : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - x ^ 2) :=
      div_le_div_of_nonneg_left hnum hx2 ht2
    linarith
  have hg0 : g 0 = 0 := by
    simp [g, hf0]
  have hhi : 0 ≤ g x := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  constructor
  · rw [hlog_eq]; dsimp [f] at hlo; linarith
  · rw [hlog_eq]; dsimp [g, f] at hhi; linarith

private lemma log_ten_decomp :
    Real.log 10 =
      23 * Real.log ((1 + (1 : ℝ) / 31) / (1 - 1 / 31)) +
      17 * Real.log ((1 + (1 : ℝ) / 49) / (1 - 1 / 49)) +
      10 * Real.log ((1 + (1 : ℝ) / 161) / (1 - 1 / 161)) := by
  have h1 : ((1 + (1 : ℝ) / 31) / (1 - 1 / 31)) = 16 / 15 := by norm_num
  have h2 : ((1 + (1 : ℝ) / 49) / (1 - 1 / 49)) = 25 / 24 := by norm_num
  have h3 : ((1 + (1 : ℝ) / 161) / (1 - 1 / 161)) = 81 / 80 := by norm_num
  rw [h1, h2, h3]
  have hpow1 : (23 : ℝ) * Real.log (16 / 15) = Real.log ((16 / 15 : ℝ) ^ (23 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hpow2 : (17 : ℝ) * Real.log (25 / 24) = Real.log ((25 / 24 : ℝ) ^ (17 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hpow3 : (10 : ℝ) * Real.log (81 / 80) = Real.log ((81 / 80 : ℝ) ^ (10 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  rw [hpow1, hpow2, hpow3]
  rw [← Real.log_mul (by positivity) (by positivity)]
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  norm_num

private def pVal : ℕ := 42528320816
private def qVal : ℕ := 18469815055

private def loQ : ℚ :=
  23 * atanhSumQ (1 / 31) 7 + 17 * atanhSumQ (1 / 49) 6 + 10 * atanhSumQ (1 / 161) 5

private def hiQ : ℚ :=
  loQ + 23 * atanhErrQ (1 / 31) 7 + 17 * atanhErrQ (1 / 49) 6 + 10 * atanhErrQ (1 / 161) 5

private lemma loQ_gt : (pVal : ℚ) / (qVal : ℚ) - 1 / 10 ^ 20 < loQ := by
  norm_num [loQ, pVal, qVal, atanhSumQ, Finset.sum_range_succ]

private lemma hiQ_lt : hiQ < (pVal : ℚ) / (qVal : ℚ) + 1 / 10 ^ 20 := by
  norm_num [hiQ, loQ, pVal, qVal, atanhSumQ, atanhErrQ, Finset.sum_range_succ]

private lemma log_ten_approx :
    |Real.log 10 - (pVal : ℝ) / (qVal : ℝ)| < 1 / (10 : ℝ) ^ 20 := by
  have hb1 := atanh_log_bounds (1 / 31) (by norm_num) (by norm_num) 7
  have hb2 := atanh_log_bounds (1 / 49) (by norm_num) (by norm_num) 6
  have hb3 := atanh_log_bounds (1 / 161) (by norm_num) (by norm_num) 5
  have hloR : ((loQ : ℚ) : ℝ) ≤ Real.log 10 := by
    rw [log_ten_decomp]
    unfold loQ
    push_cast
    rw [atanhSumQ_cast, atanhSumQ_cast, atanhSumQ_cast]
    push_cast at hb1 hb2 hb3 ⊢
    linarith [hb1.1, hb2.1, hb3.1]
  have hhiR : Real.log 10 ≤ ((hiQ : ℚ) : ℝ) := by
    rw [log_ten_decomp]
    unfold hiQ loQ
    push_cast
    rw [atanhSumQ_cast, atanhSumQ_cast, atanhSumQ_cast]
    rw [atanhErrQ_cast, atanhErrQ_cast, atanhErrQ_cast]
    push_cast at hb1 hb2 hb3 ⊢
    linarith [hb1.2, hb2.2, hb3.2]
  have hlo_gt : (pVal : ℝ) / (qVal : ℝ) - 1 / (10 : ℝ) ^ 20 < ((loQ : ℚ) : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr loQ_gt
    push_cast at h
    exact h
  have hhi_lt : ((hiQ : ℚ) : ℝ) < (pVal : ℝ) / (qVal : ℝ) + 1 / (10 : ℝ) ^ 20 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hiQ_lt
    push_cast at h
    exact h
  rw [abs_lt]
  constructor <;> linarith

private lemma coprime_pq : Nat.Coprime pVal qVal := by
  decide

private lemma rat_dist_lower (n : ℕ) (hn0 : 0 < n) (hn : n < 10 ^ 9) (j : ℤ) :
    1 / (qVal : ℝ) ≤ |(n : ℝ) * ((pVal : ℝ) / (qVal : ℝ)) - (j : ℝ)| := by
  have hqpos : (0 : ℝ) < (qVal : ℝ) := by unfold qVal; norm_num
  have hne : (n : ℤ) * (pVal : ℤ) - j * (qVal : ℤ) ≠ 0 := by
    intro heq
    have hdvdZ : (qVal : ℤ) ∣ (n : ℤ) * (pVal : ℤ) := ⟨j, by linarith⟩
    have hdvdN : qVal ∣ n * pVal := by exact_mod_cast hdvdZ
    have hq_dvd_n : qVal ∣ n := coprime_pq.symm.dvd_of_dvd_mul_right hdvdN
    have hle : qVal ≤ n := Nat.le_of_dvd hn0 hq_dvd_n
    unfold qVal at hle
    omega
  have habsZ : (1 : ℤ) ≤ |(n : ℤ) * (pVal : ℤ) - j * (qVal : ℤ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have habsR : (1 : ℝ) ≤ |(n : ℝ) * (pVal : ℝ) - (j : ℝ) * (qVal : ℝ)| := by
    exact_mod_cast habsZ
  have heqR : (n : ℝ) * ((pVal : ℝ) / (qVal : ℝ)) - (j : ℝ) =
      ((n : ℝ) * (pVal : ℝ) - (j : ℝ) * (qVal : ℝ)) / (qVal : ℝ) := by
    field_simp [hqpos.ne']
  rw [heqR, abs_div, abs_of_pos hqpos]
  exact div_le_div_of_nonneg_right habsR hqpos.le

private lemma decay_from_14 (n : ℕ) (hn : 14 ≤ n) :
    9 * (n : ℝ) ^ 2 / (10 : ℝ) ^ n ≤ 9 * (14 : ℝ) ^ 2 / (10 : ℝ) ^ 14 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hkR : (14 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
    rw [pow_succ (10 : ℝ) k, Nat.cast_succ]
    rw [div_le_div_iff₀ (by positivity) hpow]
    have hquad : 9 * ((k : ℝ) + 1) ^ 2 ≤ 9 * (k : ℝ) ^ 2 * 10 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hquad hpow.le
    linarith

private lemma bound_ge_14 (n : ℕ) (hn14 : 14 ≤ n) (hn : n < 10 ^ 9) (j : ℤ) :
    9 * (n : ℝ) ^ 2 / (10 : ℝ) ^ n < |(n : ℝ) * Real.log 10 - (j : ℝ)| := by
  have h1 := rat_dist_lower n (by omega) hn j
  have h2 := log_ten_approx
  have htri : |(n : ℝ) * ((pVal : ℝ) / (qVal : ℝ)) - (j : ℝ)| -
      |(n : ℝ) * (Real.log 10 - (pVal : ℝ) / (qVal : ℝ))| ≤
      |(n : ℝ) * Real.log 10 - (j : ℝ)| := by
    have hadd := abs_add_le
      ((n : ℝ) * Real.log 10 - (j : ℝ))
      (-((n : ℝ) * (Real.log 10 - (pVal : ℝ) / (qVal : ℝ))))
    rw [abs_neg] at hadd
    have hrew : ((n : ℝ) * Real.log 10 - (j : ℝ)) +
        -((n : ℝ) * (Real.log 10 - (pVal : ℝ) / (qVal : ℝ))) =
        (n : ℝ) * ((pVal : ℝ) / (qVal : ℝ)) - (j : ℝ) := by ring
    rw [hrew] at hadd
    linarith
  have hnR : (n : ℝ) < (10 : ℝ) ^ 9 := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have herr : |(n : ℝ) * (Real.log 10 - (pVal : ℝ) / (qVal : ℝ))| <
      (10 : ℝ) ^ 9 * (1 / (10 : ℝ) ^ 20) := by
    rw [abs_mul, abs_of_nonneg hnn]
    calc (n : ℝ) * |Real.log 10 - (pVal : ℝ) / (qVal : ℝ)|
        ≤ (n : ℝ) * (1 / (10 : ℝ) ^ 20) := mul_le_mul_of_nonneg_left h2.le hnn
      _ < (10 : ℝ) ^ 9 * (1 / (10 : ℝ) ^ 20) := by nlinarith
  have hdec := decay_from_14 n hn14
  have hnum : 9 * (14 : ℝ) ^ 2 / (10 : ℝ) ^ 14 <
      1 / (qVal : ℝ) - (10 : ℝ) ^ 9 * (1 / (10 : ℝ) ^ 20) := by
    unfold qVal
    norm_num
  linarith

private lemma log_ten_coarse :
    (2302585 : ℝ) / 1000000 < Real.log 10 ∧ Real.log 10 < (2302586 : ℝ) / 1000000 := by
  have h := abs_lt.mp log_ten_approx
  unfold pVal qVal at h
  constructor <;> linarith

private lemma small_case (n : ℕ) (b : ℤ) (j : ℤ)
    (h1 : 9 * (n : ℝ) ^ 2 / (10 : ℝ) ^ n < (n : ℝ) * (2302585 / 1000000) - (b : ℝ))
    (h2 : 9 * (n : ℝ) ^ 2 / (10 : ℝ) ^ n < ((b : ℝ) + 1) - (n : ℝ) * (2302586 / 1000000)) :
    9 * (n : ℝ) ^ 2 / (10 : ℝ) ^ n < |(n : ℝ) * Real.log 10 - (j : ℝ)| := by
  have hlog := log_ten_coarse
  have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hlo : (n : ℝ) * (2302585 / 1000000) ≤ (n : ℝ) * Real.log 10 :=
    mul_le_mul_of_nonneg_left hlog.1.le hnn
  have hhi : (n : ℝ) * Real.log 10 ≤ (n : ℝ) * (2302586 / 1000000) :=
    mul_le_mul_of_nonneg_left hlog.2.le hnn
  rcases le_or_gt j b with hjb | hjb
  · have hjbR : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hjb
    have hpos : 9 * (n : ℝ) ^ 2 / (10 : ℝ) ^ n < (n : ℝ) * Real.log 10 - (j : ℝ) := by linarith
    exact lt_of_lt_of_le hpos (le_abs_self _)
  · have hjb1 : b + 1 ≤ j := by omega
    have hjbR : (b : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjb1
    have hneg : 9 * (n : ℝ) ^ 2 / (10 : ℝ) ^ n < -((n : ℝ) * Real.log 10 - (j : ℝ)) := by linarith
    exact lt_of_lt_of_le hneg (neg_le_abs _)

end OeisA334168H2

theorem OMA.solution : OMA.R_oeis_a334168_R1.H2 := by
  intro n hn2 hn j
  by_cases h14 : 14 ≤ n
  · exact OeisA334168H2.bound_ge_14 n h14 hn j
  · interval_cases n
    · exact OeisA334168H2.small_case 2 4 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 3 6 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 4 9 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 5 11 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 6 13 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 7 16 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 8 18 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 9 20 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 10 23 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 11 25 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 12 27 j (by norm_num) (by norm_num)
    · exact OeisA334168H2.small_case 13 29 j (by norm_num) (by norm_num)
