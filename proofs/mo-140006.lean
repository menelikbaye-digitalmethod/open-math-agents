import OMAStatements.S_mo_140006

open MeasureTheory Filter Topology Real

namespace OMA.P_mo_140006

open OMA.S_mo_140006

private lemma pochhammerReal_zero (r : ℝ) : pochhammerReal r 0 = 1 := rfl

private lemma pochhammerReal_succ (r : ℝ) (n : ℕ) :
    pochhammerReal r (n + 1) = pochhammerReal r n * (r + (n : ℝ)) := by
  simp [pochhammerReal, Finset.prod_range_succ]

private lemma pochhammerReal_one (n : ℕ) : pochhammerReal 1 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [pochhammerReal_zero]
  | succ n ih =>
    rw [pochhammerReal_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma pochhammerReal_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < pochhammerReal r n := by
  unfold pochhammerReal
  exact Finset.prod_pos fun k _ => by positivity

private lemma pochhammerReal_shift (r : ℝ) (n : ℕ) :
    pochhammerReal r n * (r + (n : ℝ)) = r * pochhammerReal (r + 1) n := by
  induction n with
  | zero => simp [pochhammerReal_zero]
  | succ n ih =>
    rw [pochhammerReal_succ, pochhammerReal_succ]
    push_cast
    calc pochhammerReal r n * (r + (n : ℝ)) * (r + ((n : ℝ) + 1))
        = (r * pochhammerReal (r + 1) n) * (r + 1 + (n : ℝ)) := by
          rw [ih]; ring
      _ = r * (pochhammerReal (r + 1) n * (r + 1 + (n : ℝ))) := by ring

private lemma pochhammerReal_ratio_le_one {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (n : ℕ) :
    pochhammerReal r n / pochhammerReal s n ≤ 1 := by
  have hs : 0 < pochhammerReal s n := pochhammerReal_pos (lt_of_lt_of_le hr hrs) n
  rw [div_le_one hs]
  unfold pochhammerReal
  exact Finset.prod_le_prod (fun k _ => by positivity) (fun k _ => by linarith)

private lemma summable_poch_div_fact_mul_pow {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => pochhammerReal s n / (n.factorial : ℝ) * ((n : ℝ) + 1) * r ^ n) := by
  let f : ℕ → ℝ := fun n => pochhammerReal s n / (n.factorial : ℝ) * ((n : ℝ) + 1) * r ^ n
  have hf_pos : ∀ n : ℕ, 0 < f n := fun n => by
    have hp : 0 < pochhammerReal s n := pochhammerReal_pos hs n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    positivity
  change Summable f
  refine summable_of_ratio_test_tendsto_lt_one hr1
    (Filter.Eventually.of_forall fun n => (hf_pos n).ne') ?_
  have hratio : ∀ n : ℕ, ‖f (n + 1)‖ / ‖f n‖ =
      ((s + (n : ℝ)) / ((n : ℝ) + 1)) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) * r := by
    intro n
    rw [Real.norm_of_nonneg (hf_pos (n + 1)).le, Real.norm_of_nonneg (hf_pos n).le]
    dsimp [f]
    rw [pochhammerReal_succ, Nat.factorial_succ, pow_succ]
    have hp : pochhammerReal s n ≠ 0 := (pochhammerReal_pos hs n).ne'
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0.ne'
    push_cast
    field_simp
    ring
  simp_rw [hratio]
  have h1 : Tendsto (fun n : ℕ => (s + (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ => (s + (n : ℝ)) / ((n : ℝ) + 1)) =
        fun n : ℕ => 1 + (s - 1) / ((n : ℝ) + 1) := by
      ext n
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [hrew]
    have hdiv : Tendsto (fun n : ℕ => (s - 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) =
        fun n : ℕ => 1 + 1 / ((n : ℝ) + 1) := by
      ext n
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [hrew]
    have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  simpa using (h1.mul h2).mul (tendsto_const_nhds (x := r))

private lemma hasDerivAt_powerSeries {c : ℕ → ℝ}
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ => |c n| * (n : ℝ) * r ^ (n - 1))
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ => ∑' n : ℕ, c n * y ^ n)
      (∑' n : ℕ, c n * (n : ℝ) * x ^ (n - 1)) x := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by
    have : 0 ≤ |x| := abs_nonneg x
    dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : |x| < r := by dsimp [r]; linarith
  have hmem_x : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have hmem_0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => c n * y ^ n)
    (g' := fun n y => c n * (n : ℝ) * y ^ (n - 1))
    (hsum r hr0 hr1) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => ?_) (fun n y hy => ?_) hmem_0 ?_ hmem_x
  · simpa [mul_assoc] using (hasDerivAt_pow n y).const_mul (c n)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast n, abs_pow]
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    gcongr
  · refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [zero_pow hn, mul_zero]

private lemma summable_powerSeries_of_deriv_bound {c : ℕ → ℝ}
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ => |c n| * (n : ℝ) * r ^ (n - 1))
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => c n * x ^ n) := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by
    have : 0 ≤ |x| := abs_nonneg x
    dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : |x| ≤ r := by dsimp [r]; linarith
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (hsum r hr0 hr1)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  simp only [Nat.add_sub_cancel]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow : |x| ^ (n + 1) ≤ r ^ n := by
    rw [pow_succ]
    calc |x| ^ n * |x| ≤ r ^ n * 1 := by gcongr
      _ = r ^ n := mul_one _
  calc |c (n + 1)| * |x| ^ (n + 1)
      = |c (n + 1)| * 1 * |x| ^ (n + 1) := by ring
    _ ≤ |c (n + 1)| * ((n + 1 : ℕ) : ℝ) * r ^ n := by gcongr

private lemma tsum_powerSeries_at_zero (c : ℕ → ℝ) :
    (∑' n : ℕ, c n * (0 : ℝ) ^ n) = c 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero]

private lemma x_mul_deriv_powerSeries (c : ℕ → ℝ) (x : ℝ) :
    x * (∑' n : ℕ, c n * (n : ℝ) * x ^ (n - 1)) = ∑' n : ℕ, (n : ℝ) * c n * x ^ n := by
  rw [← tsum_mul_left]
  congr 1
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring

private lemma deriv_powerSeries_shift {c : ℕ → ℝ}
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ => |c n| * (n : ℝ) * r ^ (n - 1))
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, c n * (n : ℝ) * x ^ (n - 1)) =
      ∑' n : ℕ, c (n + 1) * ((n : ℝ) + 1) * x ^ n := by
  have hs : Summable fun n : ℕ => c n * (n : ℝ) * x ^ (n - 1) := by
    let r : ℝ := (|x| + 1) / 2
    have hr0 : 0 < r := by have := abs_nonneg x; dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hxr : |x| ≤ r := by dsimp [r]; linarith
    refine Summable.of_norm_bounded (hsum r hr0 hr1) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast n, abs_pow]
    gcongr
  rw [hs.tsum_eq_zero_add]
  simp

private lemma summable_u_deriv {A : ℝ} (hA : A < 1) :
    ∀ r : ℝ, 0 < r → r < 1 →
      Summable fun n : ℕ =>
        |pochhammerReal (1 - A) n / (n.factorial : ℝ)| * (n : ℝ) * r ^ (n - 1) := by
  intro r hr0 hr1
  have hs : 0 < 1 - A := by linarith
  have hbase := (summable_poch_div_fact_mul_pow hs hr0 hr1).mul_left (1 / r)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  have hpos : 0 < pochhammerReal (1 - A) n / (n.factorial : ℝ) :=
    div_pos (pochhammerReal_pos hs n) (by positivity)
  rw [abs_of_pos hpos]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hrne : r ≠ 0 := hr0.ne'
    have hpow : 1 / r * (pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ) *
        (((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1)) =
        pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ) *
        (((n + 1 : ℕ) : ℝ) + 1) * r ^ n := by
      rw [pow_succ]
      field_simp
    rw [hpow]
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith
    gcongr

private lemma binomial_series_eq {A x : ℝ} (hA : A < 1) (hx : |x| < 1) :
    (1 - x) ^ (A - 1) = ∑' n : ℕ, pochhammerReal (1 - A) n / (n.factorial : ℝ) * x ^ n := by
  let u : ℝ → ℝ := fun y => ∑' n : ℕ, pochhammerReal (1 - A) n / (n.factorial : ℝ) * y ^ n
  let φ : ℝ → ℝ := fun y => (1 - y) ^ (1 - A) * u y
  have hsum_u := summable_u_deriv hA
  have hderiv_φ : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ 0 y := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hdu : HasDerivAt u
        (∑' n : ℕ, pochhammerReal (1 - A) n / (n.factorial : ℝ) * (n : ℝ) * y ^ (n - 1)) y :=
      hasDerivAt_powerSeries hsum_u hy_abs
    have hdp : HasDerivAt (fun z : ℝ => (1 - z) ^ (1 - A))
        ((1 - A) * (1 - y) ^ ((1 - A) - 1) * (-1)) y := by
      have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      exact (h1.rpow_const (Or.inl h1y.ne')).congr_deriv (by ring)
    have hode : (1 - y) *
        (∑' n : ℕ, pochhammerReal (1 - A) n / (n.factorial : ℝ) * (n : ℝ) * y ^ (n - 1)) =
        (1 - A) * u y := by
      rw [sub_mul, one_mul, x_mul_deriv_powerSeries _ y,
        deriv_powerSeries_shift hsum_u hy_abs]
      have hs1 : Summable fun n : ℕ =>
          pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ) * ((n : ℝ) + 1) * y ^ n := by
        have hs0 : Summable fun n : ℕ =>
            pochhammerReal (1 - A) n / (n.factorial : ℝ) * (n : ℝ) * y ^ (n - 1) := by
          let r : ℝ := (|y| + 1) / 2
          have hr0 : 0 < r := by have := abs_nonneg y; dsimp [r]; linarith
          have hr1 : r < 1 := by dsimp [r]; linarith
          have hyr : |y| ≤ r := by dsimp [r]; linarith
          refine Summable.of_norm_bounded (hsum_u r hr0 hr1) fun n => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast n, abs_pow]
          gcongr
        simpa using (summable_nat_add_iff 1).mpr hs0
      have hs2 : Summable fun n : ℕ =>
          (n : ℝ) * (pochhammerReal (1 - A) n / (n.factorial : ℝ)) * y ^ n := by
        have hs0 : Summable fun n : ℕ =>
            pochhammerReal (1 - A) n / (n.factorial : ℝ) * (n : ℝ) * y ^ (n - 1) := by
          let r : ℝ := (|y| + 1) / 2
          have hr0 : 0 < r := by have := abs_nonneg y; dsimp [r]; linarith
          have hr1 : r < 1 := by dsimp [r]; linarith
          have hyr : |y| ≤ r := by dsimp [r]; linarith
          refine Summable.of_norm_bounded (hsum_u r hr0 hr1) fun n => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast n, abs_pow]
          gcongr
        have hmul := hs0.mul_left y
        refine hmul.congr fun n => ?_
        cases n with
        | zero => simp
        | succ n =>
          simp only [Nat.add_sub_cancel]
          rw [pow_succ]
          ring
      rw [← hs1.tsum_sub hs2, ← tsum_mul_left]
      congr 1
      ext n
      rw [pochhammerReal_succ, Nat.factorial_succ]
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hprod : HasDerivAt φ
        ((1 - A) * (1 - y) ^ ((1 - A) - 1) * (-1) * u y +
          (1 - y) ^ (1 - A) *
            (∑' n : ℕ, pochhammerReal (1 - A) n / (n.factorial : ℝ) * (n : ℝ) * y ^ (n - 1))) y :=
      hdp.mul hdu
    refine hprod.congr_deriv ?_
    have hpow : (1 - y) ^ (1 - A) = (1 - y) ^ (-A) * (1 - y) := by
      have : (1 - A : ℝ) = -A + 1 := by ring
      rw [this, Real.rpow_add h1y, Real.rpow_one]
    have hpow2 : (1 - A : ℝ) - 1 = -A := by ring
    rw [hpow2, hpow]
    calc (1 - A) * (1 - y) ^ (-A) * (-1) * u y +
            (1 - y) ^ (-A) * (1 - y) *
            (∑' n : ℕ, pochhammerReal (1 - A) n / (n.factorial : ℝ) * (n : ℝ) * y ^ (n - 1))
        = (1 - y) ^ (-A) * ((1 - y) *
            (∑' n : ℕ, pochhammerReal (1 - A) n / (n.factorial : ℝ) * (n : ℝ) * y ^ (n - 1)) -
            (1 - A) * u y) := by ring
      _ = 0 := by rw [hode, sub_self, mul_zero]
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hφeq : φ x = φ 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hderiv_φ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hderiv_φ y hy).deriv) hx_mem h0_mem
  have hφ0 : φ 0 = 1 := by
    dsimp [φ, u]
    rw [tsum_powerSeries_at_zero]
    simp [pochhammerReal_zero]
  rw [hφ0] at hφeq
  dsimp only [φ] at hφeq
  have h1x : 0 < 1 - x := by linarith [hx_mem.2]
  have hmul : (1 - x) ^ (A - 1) * (1 - x) ^ (1 - A) = 1 := by
    rw [← Real.rpow_add h1x]
    simp
  calc (1 - x) ^ (A - 1)
      = (1 - x) ^ (A - 1) * ((1 - x) ^ (1 - A) * u x) := by rw [hφeq, mul_one]
    _ = ((1 - x) ^ (A - 1) * (1 - x) ^ (1 - A)) * u x := by ring
    _ = u x := by rw [hmul, one_mul]

private lemma summable_g_deriv {α A : ℝ} (hα : 1 < α) (hA : A < 1) :
    ∀ r : ℝ, 0 < r → r < 1 →
      Summable fun n : ℕ =>
        |(pochhammerReal (1 - A) n * pochhammerReal (α - 1 - A) n) /
          (pochhammerReal (α - A) n * (n.factorial : ℝ))| * (n : ℝ) * r ^ (n - 1) := by
  intro r hr0 hr1
  have hαA : 0 < α - A := by linarith
  let C : ℝ := |α - 1 - A| / (α - A)
  have hbase := (summable_u_deriv hA r hr0 hr1).mul_left C
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, le_refl]
  | succ n =>
    have hsh := pochhammerReal_shift (α - 1 - A) (n + 1)
    have hshift_eq : (α - 1 - A) + 1 = α - A := by ring
    rw [hshift_eq] at hsh
    have hden_pos : 0 < α - 1 - A + ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hp_pos : 0 < pochhammerReal (α - A) (n + 1) := pochhammerReal_pos hαA (n + 1)
    have hratio : pochhammerReal (α - 1 - A) (n + 1) / pochhammerReal (α - A) (n + 1) =
        (α - 1 - A) / (α - 1 - A + ((n + 1 : ℕ) : ℝ)) := by
      rw [div_eq_div_iff hp_pos.ne' hden_pos.ne']
      exact hsh
    have hrew : (pochhammerReal (1 - A) (n + 1) * pochhammerReal (α - 1 - A) (n + 1)) /
        (pochhammerReal (α - A) (n + 1) * ((n + 1).factorial : ℝ)) =
        (pochhammerReal (α - 1 - A) (n + 1) / pochhammerReal (α - A) (n + 1)) *
        (pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ)) := by
      ring
    rw [hrew, hratio, abs_mul, abs_div, abs_of_pos hden_pos]
    have hleC : |α - 1 - A| / (α - 1 - A + ((n + 1 : ℕ) : ℝ)) ≤ C := by
      dsimp [C]
      gcongr
      push_cast
      linarith
    have hnonneg : 0 ≤ |pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ)| *
        ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1) := by positivity
    calc |α - 1 - A| / (α - 1 - A + ((n + 1 : ℕ) : ℝ)) *
            |pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ)| *
            ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1)
        = (|α - 1 - A| / (α - 1 - A + ((n + 1 : ℕ) : ℝ))) *
            (|pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ)| *
            ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1)) := by ring
      _ ≤ C * (|pochhammerReal (1 - A) (n + 1) / ((n + 1).factorial : ℝ)| *
            ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1)) :=
          mul_le_mul_of_nonneg_right hleC hnonneg

private lemma summable_h_deriv {α A : ℝ} (hα : 1 < α) (hA : A < 1) :
    ∀ r : ℝ, 0 < r → r < 1 →
      Summable fun n : ℕ =>
        |pochhammerReal (α - 1) n / pochhammerReal (α - A) n| * (n : ℝ) * r ^ (n - 1) := by
  intro r hr0 hr1
  have hbase := (summable_poch_div_fact_mul_pow (s := 1) zero_lt_one hr0 hr1).mul_left (1 / r)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  have hpos : 0 < pochhammerReal (α - 1) n / pochhammerReal (α - A) n :=
    div_pos (pochhammerReal_pos (by linarith) n) (pochhammerReal_pos (by linarith) n)
  rw [abs_of_pos hpos]
  have hle1 : pochhammerReal (α - 1) n / pochhammerReal (α - A) n ≤ 1 :=
    pochhammerReal_ratio_le_one (by linarith) (by linarith) n
  have hp1 : pochhammerReal 1 n / (n.factorial : ℝ) = 1 := by
    rw [pochhammerReal_one]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    exact div_self this
  rw [hp1, one_mul]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hrne : r ≠ 0 := hr0.ne'
    have hpow : 1 / r * ((((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1)) =
        (((n + 1 : ℕ) : ℝ) + 1) * r ^ n := by
      rw [pow_succ]; field_simp
    rw [hpow]
    calc pochhammerReal (α - 1) (n + 1) / pochhammerReal (α - A) (n + 1) *
            ((n + 1 : ℕ) : ℝ) * r ^ n
        ≤ 1 * ((n + 1 : ℕ) : ℝ) * r ^ n := by gcongr
      _ ≤ 1 * (((n + 1 : ℕ) : ℝ) + 1) * r ^ n := by
          have : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith
          gcongr
      _ = (((n + 1 : ℕ) : ℝ) + 1) * r ^ n := by ring

private lemma euler_transform_Ioo {α A x : ℝ} (hα : 1 < α) (hA : A < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x =
      ∑' n : ℕ, pochhammerReal (α - 1) n / pochhammerReal (α - A) n * x ^ n := by
  let a : ℕ → ℝ := fun n =>
    (pochhammerReal (1 - A) n * pochhammerReal (α - 1 - A) n) /
      (pochhammerReal (α - A) n * (n.factorial : ℝ))
  let b : ℕ → ℝ := fun n => pochhammerReal (α - 1) n / pochhammerReal (α - A) n
  let g : ℝ → ℝ := fun y => ∑' n : ℕ, a n * y ^ n
  let h : ℝ → ℝ := fun y => ∑' n : ℕ, b n * y ^ n
  let D : ℝ → ℝ := fun y => g y - (1 - y) ^ A * h y
  have hsum_g := summable_g_deriv hα hA
  have hsum_h := summable_h_deriv hα hA
  have hαA : 0 < α - A := by linarith
  have hD0 : D 0 = 0 := by
    dsimp [D, g, h, a, b]
    rw [tsum_powerSeries_at_zero, tsum_powerSeries_at_zero]
    simp [pochhammerReal_zero]
  have hderiv_g_eq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      y * (∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) + (α - 1 - A) * g y =
        (α - 1 - A) * (1 - y) ^ (A - 1) := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    rw [x_mul_deriv_powerSeries a y]
    have hs1 : Summable fun n : ℕ => (n : ℝ) * a n * y ^ n := by
      have hs0 : Summable fun n : ℕ => a n * (n : ℝ) * y ^ (n - 1) := by
        let r : ℝ := (|y| + 1) / 2
        have hr0 : 0 < r := by have := abs_nonneg y; dsimp [r]; linarith
        have hr1 : r < 1 := by dsimp [r]; linarith
        have hyr : |y| ≤ r := by dsimp [r]; linarith
        refine Summable.of_norm_bounded (hsum_g r hr0 hr1) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast n, abs_pow]
        gcongr
      refine (hs0.mul_left y).congr fun n => ?_
      cases n with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    have hs2 : Summable fun n : ℕ => (α - 1 - A) * (a n * y ^ n) :=
      (summable_powerSeries_of_deriv_bound hsum_g hy_abs).mul_left (α - 1 - A)
    rw [binomial_series_eq hA hy_abs]
    dsimp [g]
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    congr 1
    ext n
    dsimp [a]
    have hsh := pochhammerReal_shift (α - 1 - A) n
    have hshift_eq : (α - 1 - A) + 1 = α - A := by ring
    rw [hshift_eq] at hsh
    have hp : pochhammerReal (α - A) n ≠ 0 := (pochhammerReal_pos hαA n).ne'
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination pochhammerReal (1 - A) n * y ^ n * hsh
  have hderiv_h_eq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      y * (1 - y) * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)) +
        ((α - 1 - A) - (α - 1) * y) * h y = α - 1 - A := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hs_dh : Summable fun n : ℕ => (n : ℝ) * b n * y ^ n := by
      have hs0 : Summable fun n : ℕ => b n * (n : ℝ) * y ^ (n - 1) := by
        let r : ℝ := (|y| + 1) / 2
        have hr0 : 0 < r := by have := abs_nonneg y; dsimp [r]; linarith
        have hr1 : r < 1 := by dsimp [r]; linarith
        have hyr : |y| ≤ r := by dsimp [r]; linarith
        refine Summable.of_norm_bounded (hsum_h r hr0 hr1) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast n, abs_pow]
        gcongr
      refine (hs0.mul_left y).congr fun n => ?_
      cases n with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    have hs_h : Summable fun n : ℕ => b n * y ^ n :=
      summable_powerSeries_of_deriv_bound hsum_h hy_abs
    have hpart1 : y * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)) + (α - 1 - A) * h y =
        (α - 1 - A) + ∑' n : ℕ, ((n : ℝ) + α - A) * b (n + 1) * y ^ (n + 1) := by
      rw [x_mul_deriv_powerSeries b y]
      dsimp [h]
      rw [← tsum_mul_left, ← hs_dh.tsum_add (hs_h.mul_left (α - 1 - A))]
      have htot : Summable fun n : ℕ => (n : ℝ) * b n * y ^ n + (α - 1 - A) * (b n * y ^ n) :=
        hs_dh.add (hs_h.mul_left (α - 1 - A))
      rw [htot.tsum_eq_zero_add]
      congr 1
      · simp [b, pochhammerReal_zero]
      · congr 1
        ext n
        push_cast
        ring
    have hpart2 : y * (y * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)) + (α - 1) * h y) =
        ∑' n : ℕ, ((n : ℝ) + α - 1) * b n * y ^ (n + 1) := by
      rw [x_mul_deriv_powerSeries b y]
      dsimp [h]
      rw [← tsum_mul_left, ← hs_dh.tsum_add (hs_h.mul_left (α - 1)), ← tsum_mul_left]
      congr 1
      ext n
      rw [pow_succ]
      ring
    have hcoeff : ∀ n : ℕ, ((n : ℝ) + α - A) * b (n + 1) = ((n : ℝ) + α - 1) * b n := by
      intro n
      dsimp [b]
      rw [pochhammerReal_succ, pochhammerReal_succ]
      have hp1 : pochhammerReal (α - A) n ≠ 0 := (pochhammerReal_pos hαA n).ne'
      have hp2 : α - A + (n : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hsum_eq : (∑' n : ℕ, ((n : ℝ) + α - A) * b (n + 1) * y ^ (n + 1)) =
        ∑' n : ℕ, ((n : ℝ) + α - 1) * b n * y ^ (n + 1) := by
      congr 1
      ext n
      rw [hcoeff n]
    calc y * (1 - y) * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)) +
            ((α - 1 - A) - (α - 1) * y) * h y
        = (y * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)) + (α - 1 - A) * h y) -
            y * (y * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)) + (α - 1) * h y) := by ring
      _ = ((α - 1 - A) + ∑' n : ℕ, ((n : ℝ) + α - A) * b (n + 1) * y ^ (n + 1)) -
            ∑' n : ℕ, ((n : ℝ) + α - 1) * b n * y ^ (n + 1) := by rw [hpart1, hpart2]
      _ = α - 1 - A := by rw [hsum_eq, add_sub_cancel_right]
  have hderiv_D_at : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt D
        ((∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) -
          (A * (1 - y) ^ (A - 1) * (-1) * h y +
            (1 - y) ^ A * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)))) y := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hdg := hasDerivAt_powerSeries hsum_g hy_abs
    have hdh := hasDerivAt_powerSeries hsum_h hy_abs
    have hdp : HasDerivAt (fun z : ℝ => (1 - z) ^ A) (A * (1 - y) ^ (A - 1) * (-1)) y := by
      have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      exact (h1.rpow_const (Or.inl h1y.ne')).congr_deriv (by ring)
    exact hdg.sub (hdp.mul hdh)
  let F : ℝ → ℝ := fun y => y ^ (α - 1 - A) * D y
  have hderiv_F : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F 0 y := by
    intro y hy
    have hy_mem : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hdp : HasDerivAt (fun z : ℝ => z ^ (α - 1 - A))
        ((α - 1 - A) * y ^ ((α - 1 - A) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.1.ne')
    have hdD := hderiv_D_at y hy_mem
    have hprod : HasDerivAt F
        ((α - 1 - A) * y ^ ((α - 1 - A) - 1) * D y +
          y ^ (α - 1 - A) *
            ((∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) -
              (A * (1 - y) ^ (A - 1) * (-1) * h y +
                (1 - y) ^ A * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1))))) y :=
      hdp.mul hdD
    refine hprod.congr_deriv ?_
    have hpow_y : y ^ (α - 1 - A) = y ^ ((α - 1 - A) - 1) * y := by
      have : α - 1 - A = (α - 1 - A - 1) + 1 := by ring
      conv_lhs => rw [this]
      rw [Real.rpow_add hy.1, Real.rpow_one]
    have hpow_1y : (1 - y) ^ A = (1 - y) ^ (A - 1) * (1 - y) := by
      have : A = (A - 1) + 1 := by ring
      conv_lhs => rw [this]
      rw [Real.rpow_add h1y, Real.rpow_one]
    have hg_ode := hderiv_g_eq y hy_mem
    have hh_ode := hderiv_h_eq y hy_mem
    have hD_ode : y * ((∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) -
          (A * (1 - y) ^ (A - 1) * (-1) * h y +
            (1 - y) ^ A * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)))) +
        (α - 1 - A) * D y = 0 := by
      dsimp [D]
      rw [hpow_1y]
      calc y * ((∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) -
              (A * (1 - y) ^ (A - 1) * (-1) * h y +
                (1 - y) ^ (A - 1) * (1 - y) * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)))) +
            (α - 1 - A) * (g y - (1 - y) ^ (A - 1) * (1 - y) * h y)
          = (y * (∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) + (α - 1 - A) * g y) -
              (1 - y) ^ (A - 1) *
                (y * (1 - y) * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)) +
                  ((α - 1 - A) - (α - 1) * y) * h y) := by ring
        _ = (α - 1 - A) * (1 - y) ^ (A - 1) - (1 - y) ^ (A - 1) * (α - 1 - A) := by
            rw [hg_ode, hh_ode]
        _ = 0 := by ring
    rw [hpow_y]
    calc (α - 1 - A) * y ^ (α - 1 - A - 1) * D y +
            y ^ (α - 1 - A - 1) * y *
              ((∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) -
                (A * (1 - y) ^ (A - 1) * (-1) * h y +
                  (1 - y) ^ A * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1))))
        = y ^ (α - 1 - A - 1) *
            (y * ((∑' n : ℕ, a n * (n : ℝ) * y ^ (n - 1)) -
              (A * (1 - y) ^ (A - 1) * (-1) * h y +
                (1 - y) ^ A * (∑' n : ℕ, b n * (n : ℝ) * y ^ (n - 1)))) +
              (α - 1 - A) * D y) := by ring
      _ = 0 := by rw [hD_ode, mul_zero]
  have hFx_const : ∀ y ∈ Set.Ioo (0 : ℝ) 1, F y = F x := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (hderiv_F z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv_F z hz).deriv) hy hx
  have hFx_zero : F x = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨D0', hD0'⟩ : ∃ D0' : ℝ, HasDerivAt D D0' 0 := ⟨_, hderiv_D_at 0 h0_mem⟩
    have hslope : Tendsto (fun y : ℝ => D y / y) (𝓝[>] 0) (𝓝 D0') := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hD0').mono_left
        (nhdsWithin_mono (0 : ℝ) (fun y hy => ne_of_gt hy))
      refine hs.congr' (Eventually.of_forall fun y => ?_)
      simp [slope_def_field, hD0]
    have hrpow : Tendsto (fun y : ℝ => y ^ (α - A)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) (α - A) (Or.inr hαA.le)).tendsto
      rw [Real.zero_rpow hαA.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hF_to_0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hmul := hrpow.mul hslope
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      dsimp [F]
      have hpow : y ^ (α - A) / y = y ^ (α - 1 - A) := by
        have : α - A = (α - 1 - A) + 1 := by ring
        rw [this, Real.rpow_add hy.1, Real.rpow_one, mul_div_cancel_right₀ _ hy.1.ne']
      rw [← mul_div_assoc, mul_div_right_comm, hpow]
    have hF_to_Fx : Tendsto F (𝓝[>] 0) (𝓝 (F x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      exact (hFx_const y hy).symm
    exact tendsto_nhds_unique hF_to_Fx hF_to_0
  have hDx : D x = 0 := by
    have hpos : 0 < x ^ (α - 1 - A) := Real.rpow_pos_of_pos hx.1 _
    exact (mul_eq_zero.mp hFx_zero).resolve_left hpos.ne'
  have hgx : g x = (1 - x) ^ A * h x := sub_eq_zero.mp hDx
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hinv : (1 - x) ^ (-A) * (1 - x) ^ A = 1 := by
    rw [← Real.rpow_add h1x]
    simp
  change (1 - x) ^ (-A) * g x = h x
  rw [hgx, ← mul_assoc, hinv, one_mul]

private lemma summable_main_series {α A : ℝ} (hα : 1 < α) (hA : A < 1) :
    Summable (fun n : ℕ =>
      pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) := by
  have hαA : 0 < α - A := by linarith
  have h1A : 0 < 1 - A := by linarith
  have hbound : ∀ n : ℕ, pochhammerReal (α - 1) n / pochhammerReal (α - A) n ≤
      (α - A) ^ (1 - A) * (α - A + (n : ℝ)) ^ (A - 1) := by
    intro n
    have hprod_le : pochhammerReal (α - 1) n / pochhammerReal (α - A) n ≤
        Real.exp (-(1 - A) * ∑ k ∈ Finset.range n, (1 / (α - A + (k : ℝ)))) := by
      rw [pochhammerReal, pochhammerReal, ← Finset.prod_div_distrib,
        Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod (fun k _ => by positivity) fun k _ => ?_
      have hk : 0 < α - A + (k : ℝ) := by positivity
      have hrew : (α - 1 + (k : ℝ)) / (α - A + (k : ℝ)) =
          -(1 - A) * (1 / (α - A + (k : ℝ))) + 1 := by
        field_simp
        ring
      rw [hrew]
      exact Real.add_one_le_exp _
    have hlog_le : Real.log ((α - A + (n : ℝ)) / (α - A)) ≤
        ∑ k ∈ Finset.range n, (1 / (α - A + (k : ℝ))) := by
      have htelesc : ∑ k ∈ Finset.range n,
          (Real.log (α - A + ((k + 1 : ℕ) : ℝ)) - Real.log (α - A + (k : ℝ))) =
          Real.log (α - A + (n : ℝ)) - Real.log (α - A) := by
        simpa using Finset.sum_range_sub (fun k : ℕ => Real.log (α - A + (k : ℝ))) n
      rw [Real.log_div (by positivity) hαA.ne', ← htelesc]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : 0 < α - A + (k : ℝ) := by positivity
      have hk1 : 0 < α - A + ((k + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hk1.ne' hk.ne']
      have hdiv : (α - A + ((k + 1 : ℕ) : ℝ)) / (α - A + (k : ℝ)) - 1 =
          1 / (α - A + (k : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [← hdiv]
      exact Real.log_le_sub_one_of_pos (div_pos hk1 hk)
    have hexp_le : Real.exp (-(1 - A) * ∑ k ∈ Finset.range n, (1 / (α - A + (k : ℝ)))) ≤
        Real.exp (-(1 - A) * Real.log ((α - A + (n : ℝ)) / (α - A))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    refine hprod_le.trans (hexp_le.trans ?_)
    have hpos_frac : 0 < (α - A + (n : ℝ)) / (α - A) := div_pos (by positivity) hαA
    have hexp_eq : Real.exp (-(1 - A) * Real.log ((α - A + (n : ℝ)) / (α - A))) =
        ((α - A + (n : ℝ)) / (α - A)) ^ (A - 1) := by
      rw [Real.rpow_def_of_pos hpos_frac]
      congr 1
      ring
    rw [hexp_eq, Real.div_rpow (by positivity) hαA.le]
    have hinv : (α - A) ^ (A - 1) = ((α - A) ^ (1 - A))⁻¹ := by
      rw [← Real.rpow_neg hαA.le]
      congr 1; ring
    rw [hinv, div_inv_eq_mul, mul_comm]
  have hcomp : Summable (fun n : ℕ => (α - A) ^ (1 - A) * (1 / ((n : ℝ) ^ (2 - A)))) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun n => by
    have hp1 := pochhammerReal_pos (r := α - 1) (by linarith) (n + 1)
    have hp2 := pochhammerReal_pos (r := α - A) (by linarith) (n + 1)
    positivity) (fun n => ?_) ((summable_nat_add_iff 1).mpr hcomp)
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 : pochhammerReal (α - 1) (n + 1) / (pochhammerReal (α - A) (n + 1) * (α + ((n + 1 : ℕ) : ℝ))) =
      (pochhammerReal (α - 1) (n + 1) / pochhammerReal (α - A) (n + 1)) *
        (1 / (α + ((n + 1 : ℕ) : ℝ))) := by
    rw [mul_one_div, div_div]
  rw [h1]
  have hle1 := hbound (n + 1)
  have hle2 : (α - A + ((n + 1 : ℕ) : ℝ)) ^ (A - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (A - 1) :=
    Real.rpow_le_rpow_of_nonpos hm (by linarith) (by linarith)
  have hle3 : 1 / (α + ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hm (by linarith)
  have hprod_eq : ((n + 1 : ℕ) : ℝ) ^ (A - 1) * (1 / ((n + 1 : ℕ) : ℝ)) =
      1 / ((n + 1 : ℕ) : ℝ) ^ (2 - A) := by
    have hpow1 : 1 / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, one_div]
    rw [hpow1, ← Real.rpow_add hm, one_div, ← Real.rpow_neg hm.le]
    congr 1; ring
  calc (pochhammerReal (α - 1) (n + 1) / pochhammerReal (α - A) (n + 1)) *
          (1 / (α + ((n + 1 : ℕ) : ℝ)))
      ≤ ((α - A) ^ (1 - A) * (α - A + ((n + 1 : ℕ) : ℝ)) ^ (A - 1)) *
          (1 / (α + ((n + 1 : ℕ) : ℝ))) := by gcongr
    _ ≤ ((α - A) ^ (1 - A) * ((n + 1 : ℕ) : ℝ) ^ (A - 1)) *
          (1 / ((n + 1 : ℕ) : ℝ)) := by gcongr
    _ = (α - A) ^ (1 - A) * (((n + 1 : ℕ) : ℝ) ^ (A - 1) * (1 / ((n + 1 : ℕ) : ℝ))) := by ring
    _ = (α - A) ^ (1 - A) * (1 / ((n + 1 : ℕ) : ℝ) ^ (2 - A)) := by rw [hprod_eq]

private lemma integral_rpow_Ioo (r : ℝ) (hr : -1 < r) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ r = 1 / (r + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr)]
  rw [Real.zero_rpow (by linarith), Real.one_rpow, sub_zero]

private lemma part1 (α A : ℝ) (hα : 1 < α) (hA : A < 1) :
    Summable (fun n : ℕ =>
      pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
      (∑' n : ℕ, pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) ∧
    (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
      (1 / α) * hypergeometric3F2 1 (α - 1) α (α - A) (α + 1) 1 := by
  have hsum := summable_main_series hα hA
  let c : ℕ → ℝ := fun n => pochhammerReal (α - 1) n / pochhammerReal (α - A) n
  let F : ℕ → ℝ → ℝ := fun n x => c n * x ^ (α - 1 + (n : ℝ))
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n =>
    div_pos (pochhammerReal_pos (by linarith) n) (pochhammerReal_pos (by linarith) n)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioo (0 : ℝ) 1) := by
    intro n
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (α - 1 + (n : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint).const_mul (c n)
  have hF_eval : ∀ n : ℕ, ∫ x in Set.Ioo (0 : ℝ) 1, F n x = c n / (α + (n : ℝ)) := by
    intro n
    dsimp [F]
    rw [integral_const_mul, integral_rpow_Ioo (α - 1 + (n : ℝ)) (by linarith)]
    have : α - 1 + (n : ℝ) + 1 = α + (n : ℝ) := by ring
    rw [this, mul_one_div]
  have hF_norm : ∀ n : ℕ, ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖ = c n / (α + (n : ℝ)) := by
    intro n
    rw [← hF_eval n]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    exact abs_of_nonneg (mul_nonneg (hc_pos n).le (Real.rpow_nonneg hx.1.le _))
  have hF_sum : Summable fun n : ℕ => ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖ := by
    simp_rw [hF_norm]
    refine hsum.congr fun n => ?_
    dsimp [c]
    rw [div_div]
  have htsum_int := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hcongr : (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [mul_assoc, euler_transform_Ioo hα hA hx, ← tsum_mul_left]
    congr 1
    ext n
    dsimp [F, c]
    rw [← Real.rpow_natCast x n, mul_left_comm, ← Real.rpow_add hx.1]
  have hmain : (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
      ∑' n : ℕ, pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ))) := by
    rw [hcongr, ← htsum_int]
    congr 1
    ext n
    rw [hF_eval n]
    dsimp [c]
    rw [div_div]
  have h3F2 : (∑' n : ℕ, pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) =
      (1 / α) * hypergeometric3F2 1 (α - 1) α (α - A) (α + 1) 1 := by
    unfold hypergeometric3F2
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [pochhammerReal_one, one_pow, mul_one]
    have hsh := pochhammerReal_shift α n
    have hα0 : α ≠ 0 := by linarith
    have hp1 : pochhammerReal (α - A) n ≠ 0 := (pochhammerReal_pos (by linarith) n).ne'
    have hp2 : pochhammerReal (α + 1) n ≠ 0 := (pochhammerReal_pos (by linarith) n).ne'
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hαn : α + (n : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination -pochhammerReal (α - 1) n * hsh
  exact ⟨hsum, hmain, hmain.trans h3F2⟩

private lemma tsum_telescoping_A0 {α : ℝ} (hα : 1 < α) :
    (∑' n : ℕ, pochhammerReal (α - 1) n / (pochhammerReal α n * (α + (n : ℝ)))) = 1 := by
  have hterm : ∀ n : ℕ, pochhammerReal (α - 1) n / (pochhammerReal α n * (α + (n : ℝ))) =
      (α - 1) * (1 / (α - 1 + (n : ℝ)) - 1 / (α + (n : ℝ))) := by
    intro n
    have hsh := pochhammerReal_shift (α - 1) n
    have hsh_eq : α - 1 + 1 = α := by ring
    rw [hsh_eq] at hsh
    have hp : pochhammerReal α n ≠ 0 := (pochhammerReal_pos (by linarith) n).ne'
    have h1 : α - 1 + (n : ℝ) ≠ 0 := by linarith
    have h2 : α + (n : ℝ) ≠ 0 := by linarith
    field_simp
    linear_combination hsh
  simp_rw [hterm]
  have hhasSum : HasSum (fun n : ℕ =>
      (α - 1) * (1 / (α - 1 + (n : ℝ)) - 1 / (α + (n : ℝ)))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (α - 1) * (1 / (α - 1 + (n : ℝ)) - 1 / (α + (n : ℝ))) =
            1 - (α - 1) / (α - 1 + (N : ℝ)) := by
        intro N
        rw [← Finset.mul_sum]
        have htel : ∑ n ∈ Finset.range N,
            (1 / (α - 1 + (n : ℝ)) - 1 / (α - 1 + ((n + 1 : ℕ) : ℝ))) =
            1 / (α - 1 + (0 : ℕ)) - 1 / (α - 1 + (N : ℝ)) := by
          simpa using Finset.sum_range_sub' (fun k : ℕ => 1 / (α - 1 + (k : ℝ))) N
        have hcongr : ∑ n ∈ Finset.range N, (1 / (α - 1 + (n : ℝ)) - 1 / (α + (n : ℝ))) =
            ∑ n ∈ Finset.range N,
              (1 / (α - 1 + (n : ℝ)) - 1 / (α - 1 + ((n + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast; ring
        rw [hcongr, htel]
        simp only [Nat.cast_zero, add_zero]
        have hα1 : α - 1 ≠ 0 := by linarith
        have hN : α - 1 + (N : ℝ) ≠ 0 := by linarith
        field_simp
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ => (α - 1) / (α - 1 + (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (by
            have hadd : Tendsto (fun N : ℕ => (N : ℝ) + (α - 1)) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            simpa [add_comm] using hadd)
      simpa using tendsto_const_nhds.sub hlim
    · intro n
      have h1 : 0 < α - 1 + (n : ℝ) := by linarith
      have h2 : α - 1 + (n : ℝ) ≤ α + (n : ℝ) := by linarith
      have hsub : 0 ≤ 1 / (α - 1 + (n : ℝ)) - 1 / (α + (n : ℝ)) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
      exact mul_nonneg (by linarith) hsub
  exact hhasSum.tsum_eq

private lemma part2 (α : ℝ) (hα : 1 < α) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * hypergeometric2F1 1 (α - 1) α x) = 1 := by
  have h1 := (part1 α 0 hα zero_lt_one).2.1
  have hcongr : (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * hypergeometric2F1 1 (α - 1) α x) =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) ^ (-(0 : ℝ)) *
          hypergeometric2F1 (1 - 0) (α - 1 - 0) (α - 0) x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp
  rw [hcongr, h1]
  simpa using tsum_telescoping_A0 hα

private lemma part3 (α : ℝ) (hα : 1 < α) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) * hypergeometric2F1 2 α (α + 1) x) =
      α * (1 - (α - 1) * ∑' n : ℕ, 1 / (α + (n : ℝ)) ^ 2) := by
  have h1 := (part1 α (-1) hα (by norm_num)).2.1
  have hcongr : (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) * hypergeometric2F1 2 α (α + 1) x) =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (α - 1) * (1 - x) ^ (-(-1 : ℝ)) *
          hypergeometric2F1 (1 - (-1)) (α - 1 - (-1)) (α - (-1)) x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    have h11 : (1 - (-1 : ℝ)) = 2 := by norm_num
    have h12 : α - 1 - (-1 : ℝ) = α := by ring
    have h13 : α - (-1 : ℝ) = α + 1 := by ring
    have h14 : -(-1 : ℝ) = 1 := by norm_num
    rw [h11, h12, h13, h14, Real.rpow_one]
  rw [hcongr, h1]
  have hα_sub : α - (-1 : ℝ) = α + 1 := by ring
  rw [hα_sub]
  have hterm : ∀ n : ℕ,
      pochhammerReal (α - 1) n / (pochhammerReal (α + 1) n * (α + (n : ℝ))) =
        α * (pochhammerReal (α - 1) n / (pochhammerReal α n * (α + (n : ℝ)))) -
        α * ((α - 1) * (1 / (α + (n : ℝ)) ^ 2)) := by
    intro n
    have hsh1 := pochhammerReal_shift (α - 1) n
    have hsh1_eq : α - 1 + 1 = α := by ring
    rw [hsh1_eq] at hsh1
    have hsh2 := pochhammerReal_shift α n
    have hp1 : pochhammerReal α n ≠ 0 := (pochhammerReal_pos (by linarith) n).ne'
    have hp2 : pochhammerReal (α + 1) n ≠ 0 := (pochhammerReal_pos (by linarith) n).ne'
    have hαn : α + (n : ℝ) ≠ 0 := by linarith
    have hαn1 : α - 1 + (n : ℝ) ≠ 0 := by linarith
    field_simp
    linear_combination
      pochhammerReal (α - 1) n * hsh2 - α * pochhammerReal (α + 1) n * hsh1
  simp_rw [hterm]
  have hs1 : Summable fun n : ℕ =>
      pochhammerReal (α - 1) n / (pochhammerReal α n * (α + (n : ℝ))) := by
    simpa using (part1 α 0 hα zero_lt_one).1
  have hs2 : Summable fun n : ℕ => 1 / (α + (n : ℝ)) ^ 2 := by
    have hzeta : Summable fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hzeta
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hle : ((n + 1 : ℕ) : ℝ) ≤ α + (n : ℝ) := by push_cast; linarith
    nlinarith
  rw [(hs1.mul_left α).tsum_sub ((hs2.mul_left (α - 1)).mul_left α),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_telescoping_A0 hα]
  ring

private lemma part4 :
    (∫ x in Set.Ioo (0 : ℝ) 1,
        x * (1 - x) * hypergeometric2F1 2 2 3 x) = 4 - Real.pi ^ 2 / 3 := by
  have h3 := part3 2 (by norm_num)
  have hcongr : (∫ x in Set.Ioo (0 : ℝ) 1,
        x * (1 - x) * hypergeometric2F1 2 2 3 x) =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ ((2 : ℝ) - 1) * (1 - x) * hypergeometric2F1 2 2 (2 + 1) x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    norm_num
  rw [hcongr, h3]
  have hzeta := hasSum_zeta_two
  have hshift1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := hzeta.tsum_eq
    have hs := hzeta.summable
    rw [hs.tsum_eq_zero_add] at h0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, zero_add] at h0
    have hs1 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hs
    rw [← h0]
    exact hs1.hasSum
  have hshift2 : (∑' n : ℕ, (1 : ℝ) / ((2 : ℝ) + (n : ℝ)) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have h1 := hshift1.tsum_eq
    rw [hshift1.summable.tsum_eq_zero_add] at h1
    have heq : (∑' n : ℕ, (1 : ℝ) / ((2 : ℝ) + (n : ℝ)) ^ 2) =
        ∑' n : ℕ, (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ) ^ 2) := by
      congr 1
      ext n
      push_cast
      ring
    rw [heq]
    simp only [zero_add, Nat.cast_one, one_pow, div_one] at h1
    linarith
  rw [hshift2]
  ring

end OMA.P_mo_140006

theorem OMA.solution : type_of% @OMA.S_mo_140006.main :=
  ⟨OMA.P_mo_140006.part1, OMA.P_mo_140006.part2, OMA.P_mo_140006.part3, OMA.P_mo_140006.part4⟩
