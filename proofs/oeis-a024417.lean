import OMAStatements.S_oeis_a024417

/- Clark Kimberling recorded the sequence. Mats Granvik conjectured the
   asymptotic location of its maximum. B. C. Rennie and A. J. Dobson
   established its leading term, and Yaming Yu proved an additive bound
   in Bounds on the Location of the Maximum Stirling Numbers of the Second
   Kind, Theorem 1. Natalia L. Skirrow observed the implication for this
   sequence. Here the counting estimates yield the requested ratio directly. -/

namespace StirlingMode

open OMA.S_oeis_a024417 Finset

private theorem stirling_eq (n k : ℕ) : stirling2 n k = n.stirlingSecond k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [stirling2, Nat.stirlingSecond, ih]

theorem lower {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k ^ (n-k) ≤ stirling2 n k := by
  rw [stirling_eq]
  induction n, hkn using Nat.le_induction with
  | base => simp [Nat.stirlingSecond_self]
  | succ n hn ih =>
    rw [show (n+1)-k = (n-k)+1 by omega, pow_succ', Nat.stirlingSecond_succ_left n k (by omega)]
    exact (Nat.mul_le_mul_left k ih).trans (Nat.le_add_right _ _)

private theorem falling_sum (n k : ℕ) :
    ∑ j ∈ range (k+1), k.descFactorial j * stirling2 n j = k ^ n := by
  induction n with
  | zero =>
    rw [sum_range_succ']
    simp [stirling2]
  | succ n ih =>
    let f (j : ℕ) := k.descFactorial j * stirling2 n j
    let a (j : ℕ) := j * f j
    let b (j : ℕ) := (k-j) * f j
    have hs (j : ℕ) : k.descFactorial (j+1) * stirling2 (n+1) (j+1) =
        a (j+1) + b j := by
      simp only [a, b, f, stirling2, Nat.descFactorial_succ]
      ring
    have ha : (∑ j ∈ range k, a (j+1)) = ∑ j ∈ range (k+1), a j := by
      rw [sum_range_succ']
      simp [a]
    have hb : (∑ j ∈ range k, b j) = ∑ j ∈ range (k+1), b j := by
      rw [sum_range_succ]
      simp [b]
    calc
      _ = ∑ j ∈ range k, (a (j+1) + b j) := by
        rw [sum_range_succ']
        simp only [hs, show stirling2 (n+1) 0 = 0 from rfl, mul_zero, add_zero]
      _ = ∑ j ∈ range (k+1), (a j + b j) := by rw [sum_add_distrib, ha, hb, sum_add_distrib]
      _ = ∑ j ∈ range (k+1), k * f j := by
        apply sum_congr rfl
        intro j hj
        have hjk : j ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hj
        change j * f j + (k-j) * f j = k * f j
        rw [← Nat.add_mul, Nat.add_sub_of_le hjk]
      _ = k ^ (n+1) := by rw [← mul_sum, pow_succ', ← ih]

theorem upper (n k : ℕ) : k.factorial * stirling2 n k ≤ k ^ n := by
  rw [← falling_sum, ← Nat.descFactorial_self k]
  exact single_le_sum (fun j _ => Nat.zero_le (k.descFactorial j * stirling2 n j))
    (mem_range.mpr (Nat.lt_succ_self k))

end StirlingMode

namespace StirlingMode

open Filter Topology

private theorem gap_barrier {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hside : 0 ≤ (b - 1) * (x - b)) :
    b - 1 - Real.log b ≤ x - 1 - Real.log x := by
  have ht : b * (Real.log x - Real.log b) ≤ x - b := calc
    _ = b * Real.log (x / b) := by rw [Real.log_div hx.ne' hb.ne']
    _ ≤ b * (x / b - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hx hb)) hb.le
    _ = _ := by field_simp
  apply (mul_le_mul_iff_right₀ hb).mp
  nlinarith

theorem stability (r : ℕ → ℝ) (hr : ∀ᶠ n in atTop, 0 < r n)
    (h : Tendsto (fun n => r n - 1 - Real.log (r n)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hpos : 0 < b
    · have hg : 0 < b - 1 - Real.log b := by
        linarith [Real.log_lt_sub_one_of_pos hpos hb.ne]
      filter_upwards [hr, (tendsto_order.mp h).2 _ hg] with n hn hgn
      by_contra! hbad
      exact hgn.not_ge (gap_barrier hpos hn
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
    · filter_upwards [hr] with n hn
      linarith
  · intro b hb
    have hpos : 0 < b := by linarith
    have hg : 0 < b - 1 - Real.log b := by
      linarith [Real.log_lt_sub_one_of_pos hpos hb.ne']
    filter_upwards [hr, (tendsto_order.mp h).2 _ hg] with n hn hgn
    by_contra! hbad
    exact hgn.not_ge (gap_barrier hpos hn (mul_nonneg (by linarith) (by linarith)))

theorem log_factorial_lower (k : ℕ) :
    (k : ℝ) * Real.log k - k ≤ Real.log (k.factorial : ℝ) := by
  rcases k with _ | k
  · simp
  · have h₁ : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have h₂ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith [Stirling.le_log_factorial_stirling (Nat.succ_ne_zero k)]

end StirlingMode

open Filter Topology

namespace StirlingMode

noncomputable def w (n : ℕ) : ℝ := OMA.S_oeis_a024417.lambertW n
noncomputable def t (n : ℕ) : ℝ := Real.exp (w n)

private theorem mul_exp_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x * Real.exp x < y * Real.exp y :=
  (mul_lt_mul_of_pos_right hxy (Real.exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le) (hx.trans hxy.le))

private theorem w_spec (n : ℕ) : 0 ≤ w n ∧ w n * t n = n := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hex : (n : ℝ) ∈ Set.Icc (0 * Real.exp 0) (n * Real.exp n) := by
    exact ⟨by simp, le_mul_of_one_le_right hn (Real.one_le_exp hn)⟩
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc (f := fun z : ℝ => z * Real.exp z)
    hn (continuous_id.mul Real.continuous_exp).continuousOn hex
  change r * Real.exp r = n at heq
  have hleast : IsLeast {z : ℝ | 0 ≤ z ∧ (n : ℝ) ≤ z * Real.exp z} r := by
    refine ⟨⟨hr.1, heq.ge⟩, ?_⟩
    intro z hz
    by_contra! hzr
    exact (not_lt_of_ge (heq.trans_le hz.2)) (mul_exp_lt hz.1 hzr)
  have hw : w n = r := hleast.csInf_eq
  simpa only [t, hw] using And.intro hr.1 heq

theorem w_nonneg (n : ℕ) : 0 ≤ w n := (w_spec n).1

theorem w_mul_t (n : ℕ) : w n * t n = n := (w_spec n).2

theorem w_pos {n : ℕ} (hn : 0 < n) : 0 < w n := by
  refine lt_of_le_of_ne (w_nonneg n) ?_
  intro hz
  have h := w_mul_t n
  rw [← hz, zero_mul] at h
  exact (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne h

theorem t_pos (n : ℕ) : 0 < t n := Real.exp_pos _

theorem w_atTop : Tendsto w atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (b * Real.exp b)] with n hn
  by_contra! h
  exact (not_lt_of_ge (hn.trans_eq (w_mul_t n).symm)) (mul_exp_lt (w_nonneg n) h)

theorem t_atTop : Tendsto t atTop atTop := Real.tendsto_exp_atTop.comp w_atTop

theorem floor_t_ratio : Tendsto (fun n => (⌊t n⌋₊ : ℝ) / t n) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp t_atTop

theorem log_floor_t_ratio :
    Tendsto (fun n => Real.log ((⌊t n⌋₊ : ℝ) / t n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp floor_t_ratio

end StirlingMode

namespace StirlingMode

open OMA.S_oeis_a024417

theorem mode_spec {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ a n ∧ a n ≤ n ∧
    ∀ j ∈ Finset.Icc 1 n, stirling2 n j ≤ stirling2 n (a n) := by
  apply Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ ∀ j ∈ Finset.Icc 1 n, stirling2 n j ≤ stirling2 n k})
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image _ (stirling2 n) hne
  exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hm⟩

/-- Taking logs of the combinatorial upper and lower bounds on the mode. -/
theorem log_comparison {n k m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hc : k.factorial * m ^ (n - m) ≤ k ^ n)
    (hfac : (k : ℝ) * Real.log k - k ≤ Real.log (k.factorial : ℝ)) :
    ((n : ℝ) - m) * Real.log m ≤ n * Real.log k - k * Real.log k + k := by
  have hR : (k.factorial : ℝ) * (m : ℝ) ^ (n - m) ≤ (k : ℝ) ^ n := by exact_mod_cast hc
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hfr : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hlog := Real.log_le_log (show (0 : ℝ) < (k.factorial : ℝ) * (m : ℝ) ^ (n-m) by positivity) hR
  rw [Real.log_mul hfr.ne' (pow_pos hmr _).ne', Real.log_pow, Real.log_pow,
    Nat.cast_sub hmn] at hlog
  linarith

/-- The loss away from the maximum of log r - r is controlled by rounding and 1/W. -/
theorem mode_loss {N K M T W : ℝ} (hn : 0 < N) (hk : 0 < K) (hm : 1 ≤ M)
    (hmt : M ≤ T) (htw : T * W = N) (hw : 0 < W) (hlog : Real.log T = W)
    (hc : (N-M)*Real.log M ≤ N*Real.log K - K*Real.log K + K) :
    K/T - 1 - Real.log (K/T) ≤ W⁻¹ - Real.log (M/T) := by
  have hmp : 0 < M := by linarith
  have ht : 0 < T := lt_of_lt_of_le hmp hmt
  have hmcap : M * Real.log M ≤ N := by
    rw [← htw, ← hlog]
    exact mul_le_mul hmt (Real.log_le_log hmp hmt) (Real.log_nonneg hm) ht.le
  have htan := Real.log_le_sub_one_of_pos (div_pos ht hk)
  have htan' := mul_le_mul_of_nonneg_right htan hk.le
  simp only [Real.log_div ht.ne' hk.ne', sub_mul, div_mul_cancel₀ _ hk.ne', one_mul] at htan'
  have hid : K/T * N = K*W := by rw [← htw]; field_simp
  have hinv : W⁻¹ * N = T := by rw [← htw]; field_simp
  apply le_of_mul_le_mul_right _ hn
  rw [Real.log_div hk.ne' ht.ne', Real.log_div hmp.ne' ht.ne', hlog]
  rw [hlog] at htan'
  nlinarith only [hc, hmcap, htan', hid, hinv]

end StirlingMode

namespace StirlingMode

open Filter Topology OMA.S_oeis_a024417

theorem relative_mode :
    Tendsto (fun n : ℕ => (a n : ℝ) / t n) atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n => (a n : ℝ) / t n
  have hpos : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos (by exact_mod_cast (mode_spec hn).1) (t_pos n)
  apply StirlingMode.stability r hpos
  have hu : Tendsto (fun n : ℕ => (w n)⁻¹ - Real.log ((⌊t n⌋₊ : ℝ) / t n))
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp w_atTop).sub log_floor_t_ratio
  apply squeeze_zero' _ _ hu
  · filter_upwards [hpos] with n hn
    linarith [Real.log_le_sub_one_of_pos hn]
  · filter_upwards [eventually_ge_atTop 1, w_atTop.eventually_ge_atTop 1,
      t_atTop.eventually_ge_atTop 1] with n hn hw ht
    let m := ⌊t n⌋₊
    have hm : 1 ≤ m := (Nat.one_le_floor_iff _).mpr ht
    have hmt : (m : ℝ) ≤ t n := Nat.floor_le (t_pos n).le
    have hmn : m ≤ n := by
      apply Nat.floor_le_of_le
      simpa only [one_mul, w_mul_t] using mul_le_mul_of_nonneg_right hw (t_pos n).le
    have hs := mode_spec hn
    have horder := hs.2.2 m (Finset.mem_Icc.mpr ⟨hm, hmn⟩)
    have hc : (a n).factorial * m ^ (n-m) ≤ (a n)^n :=
      (Nat.mul_le_mul_left (a n).factorial ((lower hm hmn).trans horder)).trans (upper n (a n))
    have hbound := log_comparison hm hmn hc (StirlingMode.log_factorial_lower (a n))
    apply mode_loss (N := (n : ℝ))
    · exact_mod_cast hn
    · exact_mod_cast hs.1
    · exact_mod_cast hm
    · exact hmt
    · rw [mul_comm, w_mul_t]
    · linarith
    · exact Real.log_exp _
    · exact hbound

end StirlingMode

open Filter Topology OMA.S_oeis_a024417 StirlingMode in
theorem OMA.solution : type_of% @OMA.S_oeis_a024417.main := by
  have hd : Tendsto (fun n : ℕ => 1 - (t n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp t_atTop)
  have hquot := relative_mode.div hd (by norm_num : (1 : ℝ) ≠ 0)
  have hquot' : Tendsto (fun n : ℕ => ((a n : ℝ)/t n)/(1-(t n)⁻¹)) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using hquot
  apply hquot'.congr'
  filter_upwards [eventually_ge_atTop 1, t_atTop.eventually_gt_atTop 1] with n hn ht
  have hw := w_pos (n := n) hn
  have hscale : (n : ℝ) / lambertW n = t n := by
    change (n : ℝ) / w n = t n
    apply (div_eq_iff hw.ne').mpr
    rw [mul_comm, w_mul_t]
  rw [hscale]
  have ht0 := (t_pos n).ne'
  have ht1 : t n - 1 ≠ 0 := by linarith
  field_simp
