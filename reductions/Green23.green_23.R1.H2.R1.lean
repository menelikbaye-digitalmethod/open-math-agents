import OMAReductions.R_Green23_green_23_R1

-- Reduction Green23.green_23.R1.H2.R1 of Step H2 of Green's Open Problem 23
-- Credit: @AmitPinchasi

/-!
Reduction of `Green23.green_23.R1.H2` (Frantzikinakis-Klurman-Moreira 2025, Theorem 2.2(i))

Following Frantzikinakis, Klurman, and Moreira, Partition regularity of Pythagorean pairs
(Forum of Mathematics, Pi, 2025; arXiv:2309.10636, Section 3, Type I Pythagorean pairs),
we decompose the spectral correlation measure `σ` on `ℕ → ℂ` into three Borel-measurable
regimes (`Arch`, `Aperᶜ \ Arch`, and `Aper`) and prove unconditionally in this file:

1. Product-sigma-algebra Borel measurability of both the aperiodic class `Aper` and the
   Archimedean character class `Arch = {f | ∃ t : ℝ, ∀ r > 0, f r = r ^ (I * t)}` via
   countable rational sequential-compactness approximation on `[-M, M]`.
2. Membership of the trivial character `fun _ => 1` in `Arch \ Aper`, establishing
   `0 < σ {fun _ => 1} ≤ (σ.restrict Arch) Set.univ`.
3. Bochner integrability, linearity, and three-way integral decomposition of the shifted
   sector-weighted Type-I Pythagorean averages `(Q * m + 1, Q * n)` against `σ`.
4. Full Dominated Convergence upgrade (`aper_integral_tendsto_zero`) deducing `L^1(σ)`
   vanishing on `Aper` for every `Q ≥ 1` from pointwise aperiodic vanishing (`H1`).
5. Discrete positivity extraction producing `0 < n' < m'` (`n' = Q * n`, `m' = Q * m + 1`)
   with `0 < K (m' ^ 2 - n' ^ 2) (2 * m' * n')`.

The three hypotheses match Section 3 of Frantzikinakis-Klurman-Moreira (2025) one-to-one:
- `H1`: Proposition 3.1 (`P:aperiodic1'`), pointwise vanishing of sector-weighted Type-I
  Pythagorean correlations for every aperiodic completely multiplicative unit-circle function,
- `H2`: Lemma 3.2 (`L:mainvanishing1`), existence of a multiplicative Folner modulus `Q ≥ 1`
  making the non-Archimedean non-aperiodic sector integral arbitrarily small,
- `H3`: Lemma 3.3 (`L:mainpositive1`), uniform positivity of the Archimedean sector integral
  near the Pell ratio `m / n ≈ 1 + √2`.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.R_Green23_green_23_R1_H2_R1

private noncomputable def wTrap (δ : ℝ) (m n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then
    max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) / ((2 * m * n : ℕ) : ℝ))| / δ))
  else 0

private lemma wTrap_bounds (δ : ℝ) (m n : ℕ) :
    0 ≤ wTrap δ m n ∧ wTrap δ m n ≤ 1 := by
  unfold wTrap
  split_ifs
  · refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_rfl, by norm_num⟩

private noncomputable def pythAvg (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))

private def isAper (f : ℕ → ℂ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ a : ℕ,
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0)

private def isArch (f : ℕ → ℂ) : Prop :=
  ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))

private lemma tendsto_zero_iff_countable (u : ℕ → ℂ) :
    Tendsto u atTop (nhds 0) ↔
      ∀ j : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ‖u N‖ ≤ 1 / ((j : ℝ) + 1) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h j
    obtain ⟨M, hM⟩ := h (1 / ((j : ℝ) + 1)) (by positivity)
    refine ⟨M, fun N hN => ?_⟩
    have hd := hM N hN
    rw [dist_zero_right] at hd
    exact hd.le
  · intro h ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := h j
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hM N hN) hj

private theorem measurableSet_aper : MeasurableSet {f : ℕ → ℂ | isAper f} := by
  have heq : {f : ℕ → ℂ | isAper f} =
      ⋂ q : ℕ, ⋂ (_ : 0 < q), ⋂ a : ℕ, ⋂ j : ℕ, ⋃ M : ℕ, ⋂ N : ℕ, ⋂ (_ : M ≤ N),
        {f : ℕ → ℂ | ‖(∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)‖ ≤ 1 / ((j : ℝ) + 1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, isAper, tendsto_zero_iff_countable,
      Set.mem_iInter, Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iInter (fun q => MeasurableSet.iInter (fun _ =>
    MeasurableSet.iInter (fun a => MeasurableSet.iInter (fun j =>
      MeasurableSet.iUnion (fun M => MeasurableSet.iInter (fun N =>
        MeasurableSet.iInter (fun _ => ?_)))))))
  have hm_sum : Measurable (fun f : ℕ → ℂ => ∑ k ∈ Finset.Icc 1 N, f (q * k + a)) :=
    Finset.measurable_sum (Finset.Icc 1 N) (fun k _ => measurable_pi_apply (q * k + a))
  have hm_norm : Measurable (fun f : ℕ → ℂ =>
      ‖(∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)‖) :=
    (hm_sum.div_const (N : ℂ)).norm
  exact hm_norm measurableSet_Iic

private theorem measurableSet_arch : MeasurableSet {f : ℕ → ℂ | isArch f} := by
  have heq : {f : ℕ → ℂ | isArch f} =
      ⋃ M : ℕ, ⋂ R : ℕ, ⋂ j : ℕ, ⋃ q : {q : ℚ // |(q : ℝ)| ≤ (M : ℝ)},
        ⋂ r ∈ Finset.Icc 1 R,
          {f : ℕ → ℂ | ‖f r - (r : ℂ) ^ (Complex.I * ((q.1 : ℝ) : ℂ))‖ ≤
            1 / ((j : ℝ) + 1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, isArch, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨M, hM⟩ := exists_nat_ge |t|
      refine ⟨M, fun R j => ?_⟩
      have hcont : Continuous (fun s : ℝ =>
          ∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
            (r : ℂ) ^ (Complex.I * (s : ℂ))‖) := by
        refine continuous_finsetSum _ (fun r hr => ?_)
        have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        refine Continuous.norm (continuous_const.sub ?_)
        exact Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
      have h0 : (∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
          (r : ℂ) ^ (Complex.I * (t : ℂ))‖) = 0 := by simp
      have hnhds := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) (1 / ((j : ℝ) + 1)) (by positivity)
      rw [h0] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
      have hM_approx : ∃ q : ℚ, |(q : ℝ)| ≤ (M : ℝ) ∧ |(q : ℝ) - t| < δ := by
        rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
        · have ht_ge : -(M : ℝ) ≤ t := by
            have := neg_abs_le t
            linarith
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (lt_min (lt_add_of_pos_right t hδ_pos) ht_neg)
          have hq_lt_add : (q : ℝ) < t + δ := lt_of_lt_of_le hq_hi (min_le_left _ _)
          have hq_neg : (q : ℝ) < 0 := lt_of_lt_of_le hq_hi (min_le_right _ _)
          refine ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨0, by simp, by simpa using hδ_pos⟩
        · have ht_le : t ≤ (M : ℝ) := (le_abs_self t).trans hM
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (max_lt (sub_lt_self t hδ_pos) (by positivity : (0 : ℝ) < t))
          have hq_gt_sub : t - δ < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
          have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
          refine ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, hqM, hqt⟩ := hM_approx
      refine ⟨q, hqM, fun r hr => ?_⟩
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      rw [ht r hr_pos]
      have hd := hδ hqt
      rw [Real.dist_0_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at hd
      have hterm :
          ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) - (r : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ ≤
            ∑ x ∈ Finset.Icc 1 R,
              ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ :=
        Finset.single_le_sum
          (f := fun x : ℕ =>
            ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖)
          (fun _ _ => norm_nonneg _) hr
      exact hterm.trans hd.le
    · rintro ⟨M, happrox⟩
      choose q_seq hq_bound hq_close using fun n : ℕ => happrox n n
      have hmem_Icc : ∀ n : ℕ, ((q_seq n : ℚ) : ℝ) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) :=
        fun n => abs_le.mp (hq_bound n)
      obtain ⟨t, _, φ, hφ_mono, hφ_lim⟩ :=
        isCompact_Icc.isSeqCompact hmem_Icc
      refine ⟨t, fun r hr_pos => ?_⟩
      have hlim_pow : Tendsto (fun k : ℕ => (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds ((r : ℂ) ^ (Complex.I * (t : ℂ)))) := by
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        have hc : Continuous (fun s : ℝ => (r : ℂ) ^ (Complex.I * (s : ℂ))) :=
          Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
        exact hc.continuousAt.tendsto.comp hφ_lim
      have hlim_diff : Tendsto (fun k : ℕ =>
          ‖f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))‖) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop r] with k hk
        have hφk : r ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have h1 := hq_close (φ k) r (Finset.mem_Icc.mpr ⟨hr_pos, hφk⟩)
        have h2 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_trans h1 h2
      have hconst : Tendsto (fun k : ℕ =>
          (f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))) +
            (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds (0 + (r : ℂ) ^ (Complex.I * (t : ℂ)))) :=
        (tendsto_zero_iff_norm_tendsto_zero.mpr hlim_diff).add hlim_pow
      simp only [sub_add_cancel, zero_add] at hconst
      exact tendsto_nhds_unique tendsto_const_nhds hconst
  rw [heq]
  refine MeasurableSet.iUnion (fun M => MeasurableSet.iInter (fun R =>
    MeasurableSet.iInter (fun j => MeasurableSet.iUnion (fun q =>
      Finset.measurableSet_biInter (Finset.Icc 1 R) (fun r _ => ?_)))))
  exact ((measurable_pi_apply r).sub measurable_const).norm measurableSet_Iic

private lemma one_mem_arch_not_aper :
    (fun _ : ℕ => (1 : ℂ)) ∈ {f : ℕ → ℂ | isArch f} ∧
    (fun _ : ℕ => (1 : ℂ)) ∉ {f : ℕ → ℂ | isAper f} := by
  refine ⟨⟨0, fun r _ => by simp⟩, ?_⟩
  intro haper
  have h1 := haper 1 (by omega) 0
  have hev : ∀ᶠ N : ℕ in atTop,
      (∑ _k ∈ Finset.Icc 1 N, (1 : ℂ)) / (N : ℂ) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [Nat.card_Icc, hN_ne]
  have hlim1 : Tendsto (fun N : ℕ => (∑ _k ∈ Finset.Icc 1 N, (1 : ℂ)) / (N : ℂ))
      atTop (nhds 1) := tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have heq : (1 : ℂ) = 0 := tendsto_nhds_unique hlim1 h1
  exact one_ne_zero heq

private lemma pythAvg_measurable (δ : ℝ) (Q N : ℕ) :
    Measurable (pythAvg δ Q N) := by
  unfold pythAvg
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum (Finset.Icc 1 N) (fun m _ =>
    Finset.measurable_sum (Finset.Icc 1 N) (fun n _ => ?_))
  exact (measurable_const.mul (measurable_pi_apply _)).mul
    (Complex.continuous_conj.measurable.comp (measurable_pi_apply _))

private lemma pythAvg_norm_le_one {δ : ℝ} {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {f : ℕ → ℂ} (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1) :
    ‖pythAvg δ Q N f‖ ≤ 1 := by
  unfold pythAvg
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hN_pos : 0 < (N : ℝ) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hN_pos, mul_one]
  calc
    ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))‖ ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖(wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => ?_))
      by_cases hmn : 0 < n ∧ n < m
      · obtain ⟨hn, hnm⟩ := hmn
        have hlt_q : Q * n < Q * m + 1 := by nlinarith
        have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
        have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
        have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
        rw [norm_mul, norm_mul, hnorm _ hr1, norm_star, hnorm _ hr2, mul_one, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (wTrap_bounds δ m n).1]
        exact (wTrap_bounds δ m n).2
      · have hw0 : wTrap δ m n = 0 := by simp [wTrap, hmn]
        simp [hw0]
    _ = (N : ℝ) ^ 2 := by
      simp [Nat.card_Icc, sq]

private theorem aper_diff_arch_integral_tendsto_zero
    {σ : Measure (ℕ → ℂ)} [IsFiniteMeasure σ]
    (hchars : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    {δ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) {Q : ℕ} (hQ : 1 ≤ Q)
    (h_pt : ∀ f : ℕ → ℂ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
      (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
      isAper f → Tendsto (fun N : ℕ => pythAvg δ Q N f) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ∫ f in ({f | isAper f} \ {f | isArch f}), pythAvg δ Q N f ∂σ)
      atTop (nhds 0) := by
  let S_ap := ({f : ℕ → ℂ | isAper f} \ {f : ℕ → ℂ | isArch f})
  let μ := σ.restrict S_ap
  have hm_ap : MeasurableSet S_ap := measurableSet_aper.diff measurableSet_arch
  have hchars_μ : ∀ᵐ f ∂μ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s :=
    ae_restrict_of_ae hchars
  have haper_μ : ∀ᵐ f ∂μ, isAper f := by
    filter_upwards [ae_restrict_mem hm_ap] with f hf
    exact hf.1
  have hlim : ∀ᵐ f ∂μ, Tendsto (fun N : ℕ => pythAvg δ Q N f) atTop (nhds 0) := by
    filter_upwards [hchars_μ, haper_μ] with f hf hfa
    exact h_pt f hf.1 hf.2 hfa
  simpa [μ, S_ap] using tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun N => (pythAvg_measurable δ Q N).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (by
      intro N
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · filter_upwards with f
        simp [pythAvg]
      · filter_upwards [hchars_μ] with f hf
        exact pythAvg_norm_le_one hQ hNpos hf.1)
    hlim

/-- Frantzikinakis-Klurman-Moreira (2025, Proposition 3.1): for every aperiodic completely
multiplicative unit-circle function `f`, modulus `Q ≥ 1`, and width `δ ∈ (0, 1/2)`, the
trapezoid-weighted Type-I Pythagorean correlation along `(Q*m + 1, Q*n)` vanishes as `N → ∞`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℂ), (∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
    (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
    (∀ q : ℕ, 0 < q → ∀ a : ℕ,
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0)) →
    ∀ (Q : ℕ), 1 ≤ Q → ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
      Tendsto (fun N : ℕ =>
        ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((if 0 < n ∧ n < m then
              max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
                ((2 * m * n : ℕ) : ℝ))| / δ))
            else 0 : ℝ) : ℂ) *
            f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n))))
        atTop (nhds 0)

/-- Frantzikinakis-Klurman-Moreira (2025, Lemma 3.2): on the non-Archimedean pretentious
regime (`¬ isAper f ∧ ¬ isArch f`), multiplicative Folner averaging produces a modulus `Q ≥ 1`
making the integrated Type-I Pythagorean sector average smaller than any prescribed `ε > 0`
for all sufficiently large `N`. -/
def H2 : Prop :=
  ∀ (ν : Measure (ℕ → ℂ)), IsFiniteMeasure ν →
    (∀ᵐ f ∂ν, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) ∧
      ¬ (∀ q : ℕ, 0 < q → ∀ a : ℕ,
          Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ))
            atTop (nhds 0)) ∧
      ¬ (∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ)))) →
    ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε →
      ∃ Q : ℕ, 1 ≤ Q ∧ ∀ᶠ N : ℕ in atTop,
        ‖∫ f, (((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((if 0 < n ∧ n < m then
              max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
                ((2 * m * n : ℕ) : ℝ))| / δ))
            else 0 : ℝ) : ℂ) *
            f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) ∂ν‖ ≤ ε

/-- Frantzikinakis-Klurman-Moreira (2025, Lemma 3.3): for any finite measure `μ` supported on
Archimedean characters `{f | ∃ t : ℝ, ∀ r > 0, f r = r ^ (I * t)}` with `0 < μ {fun _ => 1}`,
there exist `δ ∈ (0, 1/2)` and `ρ > 0` such that uniformly for every modulus `Q ≥ 1`, the real
part of the integrated Type-I Pythagorean sector average is eventually at least `ρ`. -/
def H3 : Prop :=
  ∀ (μ : Measure (ℕ → ℂ)), IsFiniteMeasure μ → 0 < μ {fun _ => (1 : ℂ)} →
    (∀ᵐ f ∂μ, ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))) →
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < ρ ∧
      ∀ Q : ℕ, 1 ≤ Q → ∀ᶠ N : ℕ in atTop,
        ρ ≤ (∫ f, (((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((if 0 < n ∧ n < m then
              max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
                ((2 * m * n : ℕ) : ℝ))| / δ))
            else 0 : ℝ) : ℂ) *
            f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) ∂μ).re

theorem main : H1 → H2 → H3 → OMA.R_Green23_green_23_R1.H2 := by
  intro h_aper h_pret h_arch σ hfin hatom hchars K hK
  let S_aper : Set (ℕ → ℂ) := {f | isAper f}
  let S_arch : Set (ℕ → ℂ) := {f | isArch f}
  let S_mid : Set (ℕ → ℂ) := S_aperᶜ \ S_arch
  have hm_aper : MeasurableSet S_aper := measurableSet_aper
  have hm_arch : MeasurableSet S_arch := measurableSet_arch
  have hm_mid : MeasurableSet S_mid := hm_aper.compl.diff hm_arch
  obtain ⟨hone_arch, hone_not_aper⟩ := one_mem_arch_not_aper
  let μ_arch := σ.restrict S_arch
  let ν_mid := σ.restrict S_mid
  have hatom_arch : 0 < μ_arch {fun _ => (1 : ℂ)} := by
    have hsub : ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) ⊆ S_arch :=
      Set.singleton_subset_iff.mpr hone_arch
    have hm1 : MeasurableSet ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) := by
      have heq1 : ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) =
          ⋂ n : ℕ, (fun f : ℕ → ℂ => f n) ⁻¹' {(1 : ℂ)} := by
        ext f
        simp [funext_iff]
      rw [heq1]
      exact MeasurableSet.iInter (fun n => measurable_pi_apply n (measurableSet_singleton _))
    rw [Measure.restrict_apply hm1, Set.inter_eq_left.mpr hsub]
    exact hatom
  have hae_arch : ∀ᵐ f ∂μ_arch, isArch f := ae_restrict_mem hm_arch
  obtain ⟨δ, ρ, hδ0, hδ1, hρ, harch_pos⟩ := h_arch μ_arch inferInstance hatom_arch hae_arch
  have hae_mid : ∀ᵐ f ∂ν_mid, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) ∧
      ¬ isAper f ∧ ¬ isArch f := by
    filter_upwards [ae_restrict_of_ae hchars, ae_restrict_mem hm_mid] with f hf hfm
    exact ⟨hf.1, hf.2, hfm.1, hfm.2⟩
  obtain ⟨Q, hQ1, hmid_small⟩ :=
    h_pret ν_mid inferInstance hae_mid δ (ρ / 3) hδ0 hδ1 (by positivity)
  let S_ap := S_aper \ S_arch
  have hm_ap : MeasurableSet S_ap := hm_aper.diff hm_arch
  have haper_zero :=
    aper_diff_arch_integral_tendsto_zero hchars hδ0 hδ1 hQ1
      (fun f hf1 hf2 hfa => h_aper f hf1 hf2 hfa Q hQ1 δ hδ0 hδ1)
  have haper_small : ∀ᶠ N : ℕ in atTop,
      ‖∫ f in S_ap, pythAvg δ Q N f ∂σ‖ < ρ / 3 := by
    have h := (Metric.tendsto_atTop.mp haper_zero) (ρ / 3) (by positivity)
    obtain ⟨M, hM⟩ := h
    filter_upwards [eventually_ge_atTop M] with N hN
    simpa [dist_zero_right] using hM N hN
  have hall_ev := (eventually_ge_atTop 1).and
    ((harch_pos Q hQ1).and (hmid_small.and haper_small))
  obtain ⟨N, hN1, hN_arch, hN_mid, hN_aper⟩ := hall_ev.exists
  have hint_full : Integrable (pythAvg δ Q N) σ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (pythAvg_measurable δ Q N).aestronglyMeasurable ?_
    filter_upwards [hchars] with f hf
    exact pythAvg_norm_le_one hQ1 hN1 hf.1
  have hsplit1 := (integral_add_compl hm_arch hint_full).symm
  have hcompl_eq : S_archᶜ = S_ap ∪ S_mid := by
    ext f
    simp only [S_ap, S_mid, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  have hdisj : Disjoint S_ap S_mid :=
    disjoint_compl_right.mono Set.sdiff_subset Set.sdiff_subset
  have hsplit2 : ∫ f in S_archᶜ, pythAvg δ Q N f ∂σ =
      (∫ f in S_ap, pythAvg δ Q N f ∂σ) + (∫ f, pythAvg δ Q N f ∂ν_mid) := by
    rw [hcompl_eq, setIntegral_union hdisj hm_mid hint_full.integrableOn hint_full.integrableOn]
  have hre_total : 0 < (∫ f, pythAvg δ Q N f ∂σ).re := by
    rw [hsplit1, hsplit2, Complex.add_re, Complex.add_re]
    change ρ ≤ (∫ f, pythAvg δ Q N f ∂μ_arch).re at hN_arch
    change ‖∫ f, pythAvg δ Q N f ∂ν_mid‖ ≤ ρ / 3 at hN_mid
    have h1 := Complex.abs_re_le_norm (∫ f in S_ap, pythAvg δ Q N f ∂σ)
    have h2 := Complex.abs_re_le_norm (∫ f, pythAvg δ Q N f ∂ν_mid)
    rw [abs_le] at h1 h2
    linarith
  --Relate ∫ pythAvg ∂σ to weighted sum of K
  have hint_pair : ∀ m n : ℕ, 0 < n → n < m →
      Integrable (fun f : ℕ → ℂ =>
        f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) σ := by
    intro m n hn hnm
    have hlt_q : Q * n < Q * m + 1 := by nlinarith
    have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
    have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
    have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((measurable_pi_apply _).mul
        (Complex.continuous_conj.measurable.comp (measurable_pi_apply _))).aestronglyMeasurable) ?_
    filter_upwards [hchars] with f hf
    rw [norm_mul, hf.1 _ hr1, norm_star, hf.1 _ hr2, mul_one]
  have hint_term : ∀ m n : ℕ,
      Integrable (fun f : ℕ → ℂ =>
        (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))) σ := by
    intro m n
    by_cases hmn : 0 < n ∧ n < m
    · have hassoc : (fun f : ℕ → ℂ =>
          (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
            star (f (2 * (Q * m + 1) * (Q * n)))) =
          fun f => (wTrap δ m n : ℂ) *
            (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) := by
        ext f; ring
      rw [hassoc]
      exact (hint_pair m n hmn.1 hmn.2).const_mul _
    · have hw0 : wTrap δ m n = 0 := by simp [wTrap, hmn]
      simp [hw0]
  have hsum_eq : (∫ f, pythAvg δ Q N f ∂σ) =
      ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (wTrap δ m n : ℂ) *
          (K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) : ℂ) := by
    unfold pythAvg
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [integral_finsetSum _ (fun n _ => hint_term m n)]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases hmn : 0 < n ∧ n < m
      · obtain ⟨hn, hnm⟩ := hmn
        have hlt_q : Q * n < Q * m + 1 := by nlinarith
        have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
        have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
        have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
        have hassoc : (fun f : ℕ → ℂ =>
            (wTrap δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
              star (f (2 * (Q * m + 1) * (Q * n)))) =
            fun f => (wTrap δ m n : ℂ) *
              (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) := by
          ext f; ring
        rw [hassoc, integral_const_mul, (hK _ _ hr1 hr2).1]
      · have hw0 : wTrap δ m n = 0 := by simp [wTrap, hmn]
        simp [hw0]
    · intro m _
      exact integrable_finsetSum _ (fun n _ => hint_term m n)
  have hcast_real : ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      (wTrap δ m n : ℂ) *
        (K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) : ℂ) =
      ((((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTrap δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum_eq, hcast_real, Complex.ofReal_re] at hre_total
  have hN2_pos : 0 < ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hsum_pos : 0 < ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      wTrap δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hle0
    push Not at hle0
    have : ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTrap δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN2_pos.le hle0
    linarith
  have hex_pos : ∃ m ∈ Finset.Icc 1 N, ∃ n ∈ Finset.Icc 1 N,
      0 < wTrap δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hall_le
    push Not at hall_le
    have : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTrap δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) ≤ 0 :=
      Finset.sum_nonpos (fun m hm => Finset.sum_nonpos (fun n hn => hall_le m hm n hn))
    linarith
  obtain ⟨m, _, n, _, hpos_mn⟩ := hex_pos
  have hmn : 0 < n ∧ n < m := by
    by_contra hnot
    have hw0 : wTrap δ m n = 0 := by simp [wTrap, hnot]
    rw [hw0, zero_mul] at hpos_mn
    exact lt_irrefl 0 hpos_mn
  have hw_nn : 0 ≤ wTrap δ m n := (wTrap_bounds δ m n).1
  have hK_pos : 0 < K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hKle
    push Not at hKle
    have : wTrap δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw_nn hKle
    linarith
  refine ⟨Q * m + 1, Q * n, Nat.mul_pos hQ1 hmn.1, ?_, hK_pos⟩
  nlinarith

end OMA.R_Green23_green_23_R1_H2_R1
