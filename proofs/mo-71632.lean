import OMAStatements.S_mo_71632
import Mathlib

namespace OMA.P71632

open Filter Topology

/-- The lacunary series `sum_n z^(2^n)`. -/
noncomputable def F : ℂ → ℂ := fun z => ∑' n : ℕ, z ^ (2 ^ n)

lemma norm_term_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ 1) (n : ℕ) :
    ‖z ^ (2 ^ n)‖ ≤ r ^ n := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  rw [norm_pow]
  calc ‖z‖ ^ (2 ^ n) ≤ r ^ (2 ^ n) := pow_le_pow_left₀ (norm_nonneg z) hz _
    _ ≤ r ^ n := pow_le_pow_of_le_one hr0 hr (Nat.lt_two_pow_self).le

lemma summable_term {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n : ℕ => z ^ (2 ^ n)) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
    (fun n => norm_term_le le_rfl hz.le n)

lemma differentiableOn_F : DifferentiableOn ℂ F (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set r : ℝ := (‖z‖ + 1) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hzr : ‖z‖ < r := by rw [hr]; linarith
  have hd : DifferentiableOn ℂ F (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_geometric_of_lt_one ((norm_nonneg z).trans hzr.le) hr1)
      (fun i => (differentiable_pow _).differentiableOn) Metric.isOpen_ball ?_
    intro i w hw
    rw [mem_ball_zero_iff] at hw
    exact norm_term_le hw.le hr1.le i
  have hmem : z ∈ Metric.ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; exact hzr
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

/-- Along the radius towards a `2^k`-th root of unity the real part of `F` is large. -/
lemma re_F_ge (ζ : ℂ) (hζ : ‖ζ‖ = 1) (k : ℕ) (hk : ζ ^ (2 ^ k) = 1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (L : ℕ) (hL : 1 / 2 ≤ t ^ (2 ^ (k + L))) :
    -(k : ℝ) + L / 2 ≤ (F (t * ζ)).re := by
  set g : ℕ → ℂ := fun n => ((t : ℂ) * ζ) ^ (2 ^ n) with hg
  have hnorm : ‖(t : ℂ) * ζ‖ = t := by
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hs : Summable g := summable_term (by rw [hnorm]; exact ht1)
  have hsre : Summable (fun n => (g n).re) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one ht0 ht1) (fun n => ?_)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_term_le hnorm.le ht1.le n)
  have hgn : ∀ n, k ≤ n → (g n).re = t ^ (2 ^ n) := by
    intro n hn
    have h2 : (2 : ℕ) ^ n = 2 ^ k * 2 ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    have hz : ζ ^ (2 ^ n) = 1 := by rw [h2, pow_mul, hk, one_pow]
    simp only [hg, mul_pow, hz, mul_one]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hle1 : ∀ n, -1 ≤ (g n).re := by
    intro n
    have h1 : ‖g n‖ ≤ 1 := by
      simp only [hg, norm_pow, hnorm]
      exact pow_le_one₀ ht0 ht1.le
    have := Complex.abs_re_le_norm (g n)
    have := (abs_le.mp (this.trans h1)).1
    linarith
  have hF : (F (t * ζ)).re = ∑' n, (g n).re := Complex.re_tsum hs
  rw [hF]
  have hsum : ∑ n ∈ Finset.range (k + L), (g n).re ≤ ∑' n, (g n).re := by
    refine hsre.sum_le_tsum _ (fun n hn => ?_)
    rw [Finset.mem_range, not_lt] at hn
    rw [hgn n (by omega)]
    positivity
  refine le_trans ?_ hsum
  rw [Finset.sum_range_add]
  have hA : -(k : ℝ) ≤ ∑ n ∈ Finset.range k, (g n).re := by
    have := Finset.sum_le_sum (s := Finset.range k) (fun n _ => hle1 n)
    simpa using this
  have hB : (L : ℝ) / 2 ≤ ∑ n ∈ Finset.range L, (g (k + n)).re := by
    have : ∀ n ∈ Finset.range L, (1 / 2 : ℝ) ≤ (g (k + n)).re := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [hgn (k + n) (by omega)]
      refine hL.trans (pow_le_pow_of_le_one ht0 ht1.le ?_)
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Finset.sum_le_sum this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  linarith

/-- Near every boundary point there are points of the disc where `F` is large. -/
lemma exists_near (q : ℂ) (hq : ‖q‖ = 1) (ε : ℝ) (hε : 0 < ε) (M : ℝ) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ ‖z - q‖ < ε ∧ M < ‖F z‖ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * Real.pi / ε)
  have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hpi := Real.pi_pos
  have hsmall : 2 * Real.pi / 2 ^ k < ε / 2 := by
    rw [div_lt_iff₀ h2k]
    have := (div_lt_iff₀ hε).mp hk
    nlinarith
  set θ : ℝ := Complex.arg q
  set m : ℤ := ⌊θ * 2 ^ k / (2 * Real.pi)⌋
  set φ : ℝ := 2 * Real.pi * m / 2 ^ k
  have hfl1 : (m : ℝ) ≤ θ * 2 ^ k / (2 * Real.pi) := Int.floor_le _
  have hfl2 : θ * 2 ^ k / (2 * Real.pi) < m + 1 := Int.lt_floor_add_one _
  have hθφ : |θ - φ| < ε / 2 := by
    have e1 : θ - φ = 2 * Real.pi / 2 ^ k * (θ * 2 ^ k / (2 * Real.pi) - m) := by
      simp only [φ]; field_simp
    have hnn : 0 ≤ θ - φ := by
      rw [e1]; apply mul_nonneg (by positivity); linarith
    rw [abs_of_nonneg hnn]
    refine lt_of_le_of_lt ?_ hsmall
    rw [e1]
    have : θ * 2 ^ k / (2 * Real.pi) - m ≤ 1 := by linarith
    calc 2 * Real.pi / 2 ^ k * (θ * 2 ^ k / (2 * Real.pi) - m)
        ≤ 2 * Real.pi / 2 ^ k * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * Real.pi / 2 ^ k := mul_one _
  set ζ : ℂ := Complex.exp (φ * Complex.I)
  have hζn : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hζk : ζ ^ (2 ^ k) = 1 := by
    simp only [ζ]
    rw [← Complex.exp_nat_mul]
    have : ((2 ^ k : ℕ) : ℂ) * ((φ : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [φ]; push_cast; field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hqθ : q = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I q
    rw [hq] at this; simp only [Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hζq : ‖ζ - q‖ < ε / 2 := by
    have : q = ζ * Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) := by
      rw [hqθ, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, ← mul_one_sub, norm_mul, hζn, one_mul, norm_sub_rev]
    refine lt_of_le_of_lt Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs]; exact hθφ
  set L : ℕ := 2 * (⌈M⌉₊ + k + 1)
  set N : ℕ := 2 ^ (k + L)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_two_pow
  set δ : ℝ := min (ε / 4) (1 / (2 * N))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / (2 * N) := min_le_right _ _
  have hδ2 : δ ≤ ε / 4 := min_le_left _ _
  have hNδ : (N : ℝ) * δ ≤ 1 / 2 := by
    calc (N : ℝ) * δ ≤ N * (1 / (2 * N)) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ = 1 / 2 := by field_simp
  have hδhalf : δ ≤ 1 / 2 := by
    have : (N : ℝ) * δ ≥ δ := by nlinarith
    linarith
  set t : ℝ := 1 - δ
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have ht1 : t < 1 := by simp only [t]; linarith
  have htN : 1 / 2 ≤ t ^ (2 ^ (k + L)) := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) N
    simp only [t, sub_eq_add_neg]
    linarith
  refine ⟨t * ζ, ?_, ?_, ?_⟩
  · rw [norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ht1
  · have h1 : ‖(t : ℂ) * ζ - ζ‖ = δ := by
      rw [← sub_one_mul, norm_mul, hζn, mul_one]
      have : (t : ℂ) - 1 = ((-δ : ℝ) : ℂ) := by simp only [t]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
    calc ‖(t : ℂ) * ζ - q‖ = ‖((t : ℂ) * ζ - ζ) + (ζ - q)‖ := by ring_nf
      _ ≤ ‖(t : ℂ) * ζ - ζ‖ + ‖ζ - q‖ := norm_add_le _ _
      _ < ε := by rw [h1]; linarith
  · have hre := re_F_ge ζ hζn k hζk t ht0 ht1 L htN
    have hM : M < -(k : ℝ) + L / 2 := by
      have : (L : ℝ) = 2 * (⌈M⌉₊ + k + 1) := by simp only [L]; push_cast; ring
      rw [this]
      have := Nat.le_ceil M
      linarith
    exact lt_of_lt_of_le hM (hre.trans (Complex.re_le_norm _))

end OMA.P71632

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_71632.main := by
  refine ⟨OMA.P71632.F, OMA.P71632.differentiableOn_F, fun q hq => ?_⟩
  have h : ∀ n : ℕ, ∃ z : ℂ, ‖z‖ < 1 ∧ ‖z - q‖ < 1 / ((n : ℝ) + 1) ∧
      (n : ℝ) < ‖OMA.P71632.F z‖ :=
    fun n => OMA.P71632.exists_near q hq _ (by positivity) _
  choose x hx using h
  refine ⟨x, fun n => mem_ball_zero_iff.mpr (hx n).1, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hx n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact tendsto_atTop_mono (fun n => (hx n).2.2.le) tendsto_natCast_atTop_atTop
