import OMAStatements.S_oeis_a335263
import Mathlib

/-!
# RH-isolation reduction for OEIS A335263 (`oeis-a335263.R1`)

Reduces the Balazard-Saias-Yor integral identity for the Riemann zeta function on the critical line
  `-(1/pi) * integral_{t > 0} log(|zeta(1/2 + it)| / |zeta(1/2)|) / t^2 dt = -(pi/8 + gamma/4 + log(8*pi)/4 - 2)`
to two independent hypotheses:
1. `H1`: Mathlib's `RiemannHypothesis`.
2. `H2`: Unconditional analytic facts about `riemannZeta`:
   - `(riemannZeta (1/2)).re < 0` and `(deriv riemannZeta (1/2) / riemannZeta (1/2)).re = pi/4 + gamma/2 + log(8*pi)/2`,
   - Polynomial upper bound `‖riemannZeta s‖ ≤ C (1 + ‖s‖)^2` on `1/2 ≤ s.re, 1 ≤ ‖s - 1‖`,
   - Uniform local L1 log-integrability `∫_{T}^{T+1} |log ‖riemannZeta (σ + it)‖| dt ≤ C log T`
     for `1/2 ≤ σ ≤ 1` and `4 ≤ T`.

In `main`, assuming `H1` and `H2`, we prove the identity by:
- Forming the entire normalized function `g(s) = 2(1 - s) ζ(s) / ζ(1/2)`, which satisfies
  `g(1/2) = 1`, `g(conj s) = conj (g s)`, and is zero-free on `{Re s > 1/2}` under `H1`.
- Constructing a holomorphic logarithm `L` of `g` on a large disk containing `[s₀, s₀ + R] × [-R, R]`
  for `s₀ = 1/2 + ε`, bounding `‖L z‖ = O_ε(1 + log(1 + R))` via `Complex.borelCaratheodory` on
  fixed-radius disks centered at `2 + it`, and applying Cauchy's rectangle theorem to the
  second-order difference quotient of `L` at `s₀`.
- Letting `R → ∞` and subtracting the explicit `1 - s` integral `∫_{t>0} (1/2) log(1 + t^2/a^2)/t^2 dt = pi/(2a)`
  gives the exact shifted identity for every `ε ∈ (0, 1/4]`.
- Passing `ε → 0+` via dominated convergence on `(0, δ]` (even C2 behavior near `1/2`),
  compact-cover dominated convergence on `(δ, R]` using `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`,
  and the uniform tail bound on `(R, ∞)` from `H2`.

Author: gemini (2026-12-01).
-/

namespace OMA.R_oeis_a335263_R1

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators

/-! ## Section 1: Basic `riemannZeta` helpers -/

private lemma riemannZeta_ne_zero_of_RH_gt_half (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (hne1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq := hRH s hz hnt hne1
  linarith

private lemma norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
  have hs1 : 1 < s.re := by linarith
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs; linarith
  have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ s) := by
    have h1 := LSeriesSummable_one_iff.mpr hs1
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, hs_ne]
    · simp [LSeries.term_of_ne_zero hn]
  have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs1]; exact hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  have h01 : ∑ i ∈ Finset.range 2, (1 : ℂ) / (i : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs_ne]
  rw [h01] at hshift
  have hmaj_sum : HasSum (fun n : ℕ =>
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) (3 / 4 : ℝ) := by
    have htele : HasSum (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) (1 / 2 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) = 1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
      · intro k
        have hle : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by gcongr; norm_num
        linarith
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num]
    refine htele.congr_fun fun k => ?_
    simp [Nat.add_assoc]
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ ≤
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) hs
    have hinv : 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [show ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) = ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) by norm_cast]
      exact one_div_le_one_div_of_le (by positivity) hpow
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ (2 : ℕ) = 1 / 4 := by norm_num
      linarith
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hdiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
        have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; push_cast; ring
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, hdiff]
      have hsq : ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [sq]; gcongr; norm_num
      have h2 : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) ≤
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq
      have h1' : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ s.re ≤ 1 / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        simpa [Nat.add_assoc] using hinv
      linarith
  rw [← hshift.tsum_eq]
  have hnorm_sum : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖) :=
    hmaj_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
        Summable.tsum_le_tsum hle hnorm_sum hmaj_sum.summable
    _ = 3 / 4 := hmaj_sum.tsum_eq

private lemma riemannZeta_mem_slitPlane_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    riemannZeta s ∈ Complex.slitPlane := by
  have h := norm_riemannZeta_sub_one_le hs
  have hre : |(riemannZeta s).re - 1| ≤ 3 / 4 := by
    have := Complex.abs_re_le_norm (riemannZeta s - 1)
    simpa using this.trans h
  left
  linarith [(abs_le.mp hre).1]

private lemma norm_log_riemannZeta_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖Complex.log (riemannZeta s)‖ ≤ 7 := by
  have h := norm_riemannZeta_sub_one_le hs
  have hup : ‖riemannZeta s‖ ≤ 7 / 4 := by
    have := norm_sub_norm_le (riemannZeta s) 1
    simp only [norm_one] at this; linarith
  have hlo : 1 / 4 ≤ ‖riemannZeta s‖ := by
    have := norm_sub_norm_le 1 (riemannZeta s)
    simp only [norm_one, norm_sub_rev] at this; linarith
  have hlog : |Real.log ‖riemannZeta s‖| ≤ 3 := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖riemannZeta s‖ :=
        Real.log_le_log (by norm_num) hlo
      have h2 : Real.log (4 : ℝ) ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [one_div, Real.log_inv] at h1; linarith
    · have h1 : Real.log ‖riemannZeta s‖ ≤ Real.log (7 / 4 : ℝ) :=
        Real.log_le_log (by linarith) hup
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
  have harg : |Complex.arg (riemannZeta s)| ≤ 4 := by
    linarith [Complex.abs_arg_le_pi (riemannZeta s), Real.pi_lt_four]
  rw [Complex.log]
  calc ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ) + ((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖
      ≤ ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ)‖ + ‖((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖ :=
        norm_add_le _ _
    _ = |Real.log ‖riemannZeta s‖| + |Complex.arg (riemannZeta s)| := by simp [Complex.norm_real]
    _ ≤ 7 := by linarith

private lemma riemannZeta_real_im (σ : ℝ) : (riemannZeta (σ : ℂ)).im = 0 := by
  have h := riemannZeta_conj (σ : ℂ)
  rw [Complex.conj_ofReal] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

private lemma deriv_riemannZeta_real_im {σ : ℝ} (hσ : σ ≠ 1) :
    (deriv riemannZeta (σ : ℂ)).im = 0 := by
  have hd : HasDerivAt riemannZeta (deriv riemannZeta (σ : ℂ)) (σ : ℂ) :=
    (differentiableAt_riemannZeta (by exact_mod_cast hσ)).hasDerivAt
  have hcomp : HasDerivAt (fun x : ℝ => riemannZeta (x : ℂ)) (deriv riemannZeta (σ : ℂ)) σ := by
    simpa [Function.comp_def, mul_one] using hd.comp_ofReal
  have him : HasDerivAt (fun x : ℝ => (riemannZeta (x : ℂ)).im) (deriv riemannZeta (σ : ℂ)).im σ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hcomp
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 σ := hasDerivAt_const σ (0 : ℝ)
  have heq : (fun x : ℝ => (riemannZeta (x : ℂ)).im) = (fun _ : ℝ => (0 : ℝ)) := by
    ext x; exact riemannZeta_real_im x
  rw [heq] at him
  exact him.unique h0

/-! ## Section 2: Normalized entire function `g` -/

private noncomputable def g (s : ℂ) : ℂ :=
  if s = 1 then -2 / riemannZeta (1 / 2 : ℂ)
  else 2 * (1 - s) * riemannZeta s / riemannZeta (1 / 2 : ℂ)

private lemma riemannZeta_half_ne_zero (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0) :
    riemannZeta (1 / 2 : ℂ) ≠ 0 := by
  intro h; rw [h, zero_re] at hneg; linarith

private lemma g_half (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0) : g (1 / 2 : ℂ) = 1 := by
  have hne : (1 / 2 : ℂ) ≠ 1 := by norm_num
  have hz : riemannZeta (1 / 2 : ℂ) ≠ 0 := riemannZeta_half_ne_zero hneg
  dsimp [g]; rw [if_neg hne]
  have h1 : (2 : ℂ) * (1 - 1 / 2) = 1 := by norm_num
  rw [h1, one_mul, div_self hz]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
  have h1 : Real.sqrt (max b 0 ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq (le_max_right b 0)] at h1
  exact (le_max_left b 0).trans h1

private lemma continuousAt_of_tendsto_nhdsWithin_compl {E : Type*} [PseudoMetricSpace E]
    {f : ℂ → E} {c : ℂ} (h : Tendsto f (𝓝[≠] c) (𝓝 (f c))) : ContinuousAt f c := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp h) ε hε
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with z hz
  by_cases hzc : z = c
  · subst hzc; simpa using hε
  · exact hz hzc

private lemma g_conj (s : ℂ) : g (starRingEnd ℂ s) = starRingEnd ℂ (g s) := by
  have hz_half : starRingEnd ℂ (riemannZeta (1 / 2 : ℂ)) = riemannZeta (1 / 2 : ℂ) := by
    have h := riemannZeta_conj (1 / 2 : ℂ)
    have h12 : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [map_div₀, map_one, map_ofNat]
    rw [h12] at h; exact h.symm
  by_cases hs : s = 1
  · subst hs
    dsimp [g]; rw [if_pos (by simp : starRingEnd ℂ (1 : ℂ) = 1), if_pos rfl]
    simp only [map_div₀, map_neg, map_ofNat, hz_half]
  · have hsc : starRingEnd ℂ s ≠ 1 := by
      intro h; apply hs
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    dsimp [g]; rw [if_neg hsc, if_neg hs, riemannZeta_conj]
    simp only [map_div₀, map_mul, map_sub, map_one, map_ofNat, hz_half]

private lemma g_real_im (σ : ℝ) : (g (σ : ℂ)).im = 0 := by
  have h := g_conj (σ : ℂ)
  rw [Complex.conj_ofReal] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

private lemma g_norm_even (σ t : ℝ) :
    ‖g ((σ : ℂ) + (-t : ℂ) * I)‖ = ‖g ((σ : ℂ) + (t : ℂ) * I)‖ := by
  have h : ((σ : ℂ) + (-t : ℂ) * I) = starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * I) := by
    simp
  rw [h, g_conj, Complex.norm_conj]

private lemma g_differentiable : Differentiable ℂ g := by
  have hdiff_compl : DifferentiableOn ℂ g (univ \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := by simpa using hs
    have hev : g =ᶠ[𝓝 s] fun z => 2 * (1 - z) * riemannZeta z / riemannZeta (1 / 2 : ℂ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      dsimp [g]; rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]
    have hd : DifferentiableAt ℂ (fun z => 2 * (1 - z) * riemannZeta z / riemannZeta (1 / 2 : ℂ)) s := by
      exact (((differentiableAt_const 2).mul ((differentiableAt_const 1).sub differentiableAt_id)).mul
        (differentiableAt_riemannZeta hs1)).div_const _
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hcont1 : ContinuousAt g 1 := by
    apply continuousAt_of_tendsto_nhdsWithin_compl
    have hres := riemannZeta_residue_one
    have hmul : Tendsto (fun z : ℂ => (-2 / riemannZeta (1 / 2 : ℂ)) * ((z - 1) * riemannZeta z))
        (𝓝[≠] 1) (𝓝 ((-2 / riemannZeta (1 / 2 : ℂ)) * 1)) :=
      tendsto_const_nhds.mul hres
    rw [mul_one] at hmul
    have hg1 : g 1 = -2 / riemannZeta (1 / 2 : ℂ) := by dsimp [g]; rw [if_pos rfl]
    rw [hg1]
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : z ≠ 1 := hz
    dsimp [g]; rw [if_neg hz1]; ring
  have hdiff_univ : DifferentiableOn ℂ g univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp
      ⟨hdiff_compl, hcont1⟩
  exact differentiableOn_univ.mp hdiff_univ

private lemma g_ne_zero_of_RH (hRH : RiemannHypothesis)
    (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0) {s : ℂ} (hre : 1 / 2 < s.re) : g s ≠ 0 := by
  have hz_half : riemannZeta (1 / 2 : ℂ) ≠ 0 := riemannZeta_half_ne_zero hneg
  by_cases hs : s = 1
  · subst hs; dsimp [g]; rw [if_pos rfl]; exact div_ne_zero (by norm_num) hz_half
  · dsimp [g]; rw [if_neg hs]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hs)))
      (riemannZeta_ne_zero_of_RH_gt_half hRH hre hs)) hz_half

private lemma g_real_pos (hRH : RiemannHypothesis) (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0)
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) : 0 < (g (σ : ℂ)).re := by
  have hcont : Continuous (fun x : ℝ => (g (x : ℂ)).re) :=
    Complex.continuous_re.comp (g_differentiable.continuous.comp Complex.continuous_ofReal)
  have hhalf : (g ((1 / 2 : ℝ) : ℂ)).re = 1 := by
    have : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [this, g_half hneg, one_re]
  by_contra hle
  push Not at hle
  have hlt : 1 / 2 < σ := by
    rcases eq_or_lt_of_le hσ with rfl | h
    · linarith
    · exact h
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g (σ : ℂ)).re (g ((1 / 2 : ℝ) : ℂ)).re := ⟨hle, by linarith⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn h0_mem
  have hc_ne_half : c ≠ 1 / 2 := by intro h; subst h; linarith
  have hc_gt : 1 / 2 < c := lt_of_le_of_ne hc_mem.1 (Ne.symm hc_ne_half)
  have hg0 : g (c : ℂ) = 0 := Complex.ext hc_eq (g_real_im c)
  exact g_ne_zero_of_RH hRH hneg (by simpa using hc_gt) hg0

private lemma g_poly_bound (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0)
    (hPoly : ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2) :
    ∃ C_g > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → ‖g s‖ ≤ C_g * (1 + ‖s‖) ^ 3 := by
  obtain ⟨C, hC, hPoly⟩ := hPoly
  have hz_pos : 0 < ‖riemannZeta (1 / 2 : ℂ)‖ := norm_pos_iff.mpr (riemannZeta_half_ne_zero hneg)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn
    g_differentiable.continuous.continuousOn
  let C_g : ℝ := max (max M₁ 1) (2 * C / ‖riemannZeta (1 / 2 : ℂ)‖)
  have hCg_pos : 0 < C_g := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_right M₁ 1).trans (le_max_left _ _))
  refine ⟨C_g, hCg_pos, fun s hs => ?_⟩
  by_cases h1 : ‖s - 1‖ ≤ 1
  · have hmem : s ∈ closedBall (1 : ℂ) 1 := by rwa [mem_closedBall, dist_eq_norm]
    have hb : ‖g s‖ ≤ M₁ := hM₁ s hmem
    have hpow : (1 : ℝ) ≤ (1 + ‖s‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg s])
    have hM : M₁ ≤ C_g := (le_max_left M₁ 1).trans (le_max_left _ _)
    nlinarith
  · push Not at h1
    have hs1 : s ≠ 1 := by intro h; subst h; simp at h1; linarith
    dsimp [g]; rw [if_neg hs1, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have h1s : ‖1 - s‖ ≤ 1 + ‖s‖ := by
      calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le 1 s
        _ = 1 + ‖s‖ := by rw [norm_one]
    have hZ := hPoly s hs h1.le
    calc 2 * ‖1 - s‖ * ‖riemannZeta s‖ / ‖riemannZeta (1 / 2 : ℂ)‖
        ≤ 2 * (1 + ‖s‖) * (C * (1 + ‖s‖) ^ 2) / ‖riemannZeta (1 / 2 : ℂ)‖ := by gcongr
      _ = (2 * C / ‖riemannZeta (1 / 2 : ℂ)‖) * (1 + ‖s‖) ^ 3 := by ring
      _ ≤ C_g * (1 + ‖s‖) ^ 3 := by
          gcongr; exact le_max_right _ _

/-! ## Section 3: Holomorphic logarithm of `g` and Borel-Caratheodory bound -/

private lemma log_g_on_ball (hRH : RiemannHypothesis) (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0)
    {c : ℂ} {Rad : ℝ} (_hRad : 0 < Rad) (hre_ball : ∀ z ∈ ball c Rad, 1 / 2 < z.re)
    {s₀ : ℝ} (hs₀_mem : (s₀ : ℂ) ∈ ball c Rad) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball c Rad) ∧
      L (s₀ : ℂ) = (Real.log (g (s₀ : ℂ)).re : ℂ) ∧
      (∀ z ∈ ball c Rad, HasDerivAt L (deriv g z / g z) z) ∧
      (∀ z ∈ ball c Rad, Complex.exp (L z) = g z) := by
  have hg_ne : ∀ z ∈ ball c Rad, g z ≠ 0 := fun z hz => g_ne_zero_of_RH hRH hneg (hre_ball z hz)
  have hlogD_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c Rad) :=
    (g_differentiable.differentiableOn.deriv isOpen_ball).div g_differentiable.differentiableOn hg_ne
  obtain ⟨L, hLs₀, hL_deriv⟩ :=
    hlogD_diff.isExactOn_ball.with_val_at (s₀ : ℂ) (Real.log (g (s₀ : ℂ)).re : ℂ)
  have hL_diff : DifferentiableOn ℂ L (ball c Rad) :=
    fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hs₀_re : 1 / 2 < s₀ := by simpa using hre_ball (s₀ : ℂ) hs₀_mem
  have hg_s₀_pos : 0 < (g (s₀ : ℂ)).re := g_real_pos hRH hneg hs₀_re.le
  have hexp_s₀ : Complex.exp (L (s₀ : ℂ)) = g (s₀ : ℂ) := by
    rw [hLs₀, ← Complex.ofReal_exp, Real.exp_log hg_s₀_pos]
    exact Complex.ext (by simp) (g_real_im s₀).symm
  have hexp_eq : ∀ z ∈ ball c Rad, Complex.exp (L z) = g z := by
    have hconst : ∀ z ∈ ball c Rad, HasDerivAt (fun w => g w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have h1 := g_differentiable z |>.hasDerivAt
      have h2 := (hL_deriv z hz).neg.cexp
      have H := h1.mul h2
      have h0 : deriv g z * Complex.exp (-L z) +
          g z * (Complex.exp (-L z) * -(deriv g z / g z)) = 0 := by
        field_simp [hg_ne z hz]; ring
      change HasDerivAt (fun w => g w * Complex.exp (-L w))
        (deriv g z * Complex.exp (-L z) + g z * (Complex.exp (-L z) * -(deriv g z / g z))) z at H
      rwa [h0] at H
    have hval : g (s₀ : ℂ) * Complex.exp (-L (s₀ : ℂ)) = 1 := by
      rw [Complex.exp_neg, hexp_s₀, mul_inv_cancel₀ (hg_ne (s₀ : ℂ) hs₀_mem)]
    intro z hz
    have hEq := (convex_ball c Rad).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz hs₀_mem
    rw [hval] at hEq
    calc Complex.exp (L z) = (g z * Complex.exp (-L z)) * Complex.exp (L z) := by rw [hEq, one_mul]
      _ = g z := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  exact ⟨L, hL_diff, hLs₀, hL_deriv, hexp_eq⟩

private lemma log_g_eq_principal_gt2 (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0)
    {c : ℂ} {Rad s₀ : ℝ} {L : ℂ → ℂ}
    (hs₀_le3 : s₀ < 3)
    (hLs₀ : L (s₀ : ℂ) = (Real.log (g (s₀ : ℂ)).re : ℂ))
    (hL_deriv : ∀ z ∈ ball c Rad, HasDerivAt L (deriv g z / g z) z)
    (hL_exp : ∀ z ∈ ball c Rad, Complex.exp (L z) = g z)
    (hseg : ∀ x ∈ Set.Icc s₀ 3, (x : ℂ) ∈ ball c Rad) :
    ∀ w ∈ ball c Rad, 2 < w.re →
      L w = Complex.log (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) + Complex.log (riemannZeta w) := by
  have hz_eq : riemannZeta (1 / 2 : ℂ) = ((riemannZeta (1 / 2 : ℂ)).re : ℂ) :=
    Complex.ext rfl (by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, riemannZeta_real_im, Complex.ofReal_im])
  have hlin_slit : ∀ w : ℂ, 3 / 2 ≤ w.re → 2 * (1 - w) / riemannZeta (1 / 2 : ℂ) ∈ Complex.slitPlane := by
    intro w hw
    left
    rw [hz_eq, div_ofReal_re]
    have hnum : (2 * (1 - w)).re = 2 * (1 - w.re) := by simp
    rw [hnum]
    exact div_pos_of_neg_of_neg (by linarith) hneg
  let U : Set ℂ := ball c Rad ∩ {w : ℂ | 2 < w.re}
  have hU_open : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hU_conv : Convex ℝ U := (convex_ball c Rad).inter (convex_halfSpace_re_gt 2)
  have h3_mem : (3 : ℂ) ∈ U := ⟨by simpa using hseg 3 ⟨hs₀_le3.le, le_rfl⟩, by norm_num⟩
  have hL3_real : (L (3 : ℂ)).im = 0 := by
    have hderiv_im : ∀ x ∈ Set.Icc s₀ 3, HasDerivAt (fun t : ℝ => (L (t : ℂ)).im) 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun t : ℝ => L (t : ℂ)) (deriv g (x : ℂ) / g (x : ℂ)) x := by
        simpa [Function.comp_def, mul_one] using (hL_deriv (x : ℂ) (hseg x hx)).comp_ofReal
      have h2 : HasDerivAt (fun t : ℝ => (L (t : ℂ)).im) (deriv g (x : ℂ) / g (x : ℂ)).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
      have hdg_im : (deriv g (x : ℂ)).im = 0 := by
        have hd : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (x : ℂ)) x := by
          simpa [Function.comp_def, mul_one] using (g_differentiable (x : ℂ)).hasDerivAt.comp_ofReal
        have hi : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) (deriv g (x : ℂ)).im x :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
        have heq : (fun t : ℝ => (g (t : ℂ)).im) = fun _ => (0 : ℝ) := by ext t; exact g_real_im t
        rw [heq] at hi; exact hi.unique (hasDerivAt_const x (0 : ℝ))
      have hg_im : (g (x : ℂ)).im = 0 := g_real_im x
      have hdiv_im : (deriv g (x : ℂ) / g (x : ℂ)).im = 0 := by
        rw [Complex.div_im, hdg_im, hg_im]; ring
      rwa [hdiv_im] at h2
    have hconst := (convex_Icc s₀ 3).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hderiv_im x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc hs₀_le3 x hx)
          (hderiv_im x hx).differentiableAt, (hderiv_im x hx).hasFDerivAt.fderiv]
        ext; simp)
      ⟨hs₀_le3.le, le_rfl⟩ ⟨le_rfl, hs₀_le3.le⟩
    have h3c : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
    rw [h3c] at hconst
    rw [hconst, hLs₀, Complex.ofReal_im]
  let L₀ : ℂ → ℂ := fun w =>
    Complex.log (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) + Complex.log (riemannZeta w)
  have hL₀_3_eq : L (3 : ℂ) = L₀ (3 : ℂ) := by
    have hlin3_pos : 0 < (2 * (1 - (3 : ℂ)) / riemannZeta (1 / 2 : ℂ)).re := by
      rw [hz_eq, div_ofReal_re]
      have : (2 * (1 - (3 : ℂ))).re = -4 := by norm_num
      rw [this]; exact div_pos_of_neg_of_neg (by norm_num) hneg
    have hlin3_im : (2 * (1 - (3 : ℂ)) / riemannZeta (1 / 2 : ℂ)).im = 0 := by
      rw [hz_eq, div_ofReal_im]; norm_num
    have hz3_pos : 0 < (riemannZeta (3 : ℂ)).re := by
      have h := norm_riemannZeta_sub_one_le (s := (3 : ℂ)) (by norm_num)
      have hre := Complex.abs_re_le_norm (riemannZeta (3 : ℂ) - 1)
      simp only [sub_re, one_re] at hre; linarith [(abs_le.mp (hre.trans h)).1]
    have hz3_im : (riemannZeta (3 : ℂ)).im = 0 := by
      have : (3 : ℂ) = ((3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, riemannZeta_real_im]
    have hL₀_im : (L₀ (3 : ℂ)).im = 0 := by
      simp only [L₀, add_im, Complex.log_im,
        Complex.arg_eq_zero_iff.mpr ⟨hlin3_pos.le, hlin3_im⟩,
        Complex.arg_eq_zero_iff.mpr ⟨hz3_pos.le, hz3_im⟩, add_zero]
    have hexp_eq : Complex.exp (L (3 : ℂ)) = Complex.exp (L₀ (3 : ℂ)) := by
      rw [hL_exp (3 : ℂ) h3_mem.1]
      dsimp [L₀]
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hlin_slit (3 : ℂ) (by norm_num))),
        Complex.exp_log (Complex.slitPlane_ne_zero (riemannZeta_mem_slitPlane_of_two_le_re (by norm_num)))]
      dsimp [g]; rw [if_neg (by norm_num : (3 : ℂ) ≠ 1)]; ring
    have hre_exp : Real.exp (L (3 : ℂ)).re = Real.exp (L₀ (3 : ℂ)).re := by
      have h1 := congrArg (fun z : ℂ => ‖z‖) hexp_eq
      simpa only [Complex.norm_exp] using h1
    exact Complex.ext (Real.exp_injective hre_exp) (by linarith)
  have hU_deriv : ∀ w ∈ U, HasDerivAt (fun z => L z - L₀ z) 0 w := by
    intro w hw
    have hw_re : 2 < w.re := hw.2
    have hw_ne1 : w ≠ 1 := by intro h; subst h; norm_num at hw_re
    have h1 := hL_deriv w hw.1
    have hlin_d : HasDerivAt (fun z : ℂ => 2 * (1 - z) / riemannZeta (1 / 2 : ℂ))
        (-2 / riemannZeta (1 / 2 : ℂ)) w := by
      have ha : HasDerivAt (fun z : ℂ => 2 * (1 - z)) (2 * (0 - 1)) w :=
        ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).const_mul 2
      have hb := ha.div_const (riemannZeta (1 / 2 : ℂ))
      have hs : 2 * (0 - 1 : ℂ) / riemannZeta (1 / 2 : ℂ) = -2 / riemannZeta (1 / 2 : ℂ) := by ring
      rwa [hs] at hb
    have hz_d : HasDerivAt riemannZeta (deriv riemannZeta w) w :=
      (differentiableAt_riemannZeta hw_ne1).hasDerivAt
    have hL₀_d : HasDerivAt L₀
        ((-2 / riemannZeta (1 / 2 : ℂ)) / (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) +
          deriv riemannZeta w / riemannZeta w) w :=
      (hlin_d.clog (hlin_slit w (by linarith))).add (hz_d.clog (riemannZeta_mem_slitPlane_of_two_le_re hw_re.le))
    have hg_d : HasDerivAt g
        ((-2 / riemannZeta (1 / 2 : ℂ)) * riemannZeta w +
          (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) * deriv riemannZeta w) w := by
      have hev : g =ᶠ[𝓝 w] fun z => (2 * (1 - z) / riemannZeta (1 / 2 : ℂ)) * riemannZeta z := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hw_ne1] with z hz
        dsimp [g]; rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]; ring
      exact (hlin_d.mul hz_d).congr_of_eventuallyEq hev
    have hdg : deriv g w = (-2 / riemannZeta (1 / 2 : ℂ)) * riemannZeta w +
        (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) * deriv riemannZeta w := hg_d.deriv
    have hg_val : g w = (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) * riemannZeta w := by
      dsimp [g]; rw [if_neg hw_ne1]; ring
    have hlin_ne : 2 * (1 - w) / riemannZeta (1 / 2 : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero (hlin_slit w (by linarith))
    have hz_ne : riemannZeta w ≠ 0 :=
      Complex.slitPlane_ne_zero (riemannZeta_mem_slitPlane_of_two_le_re hw_re.le)
    have hzh_ne : riemannZeta (1 / 2 : ℂ) ≠ 0 := riemannZeta_half_ne_zero hneg
    have h1w_ne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr hw_ne1.symm
    have hsub := h1.sub hL₀_d
    have hzero : deriv g w / g w -
        ((-2 / riemannZeta (1 / 2 : ℂ)) / (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) +
          deriv riemannZeta w / riemannZeta w) = 0 := by
      rw [hdg, hg_val]; field_simp [hlin_ne, hz_ne, hzh_ne, h1w_ne]; ring
    rwa [hzero] at hsub
  intro w hw_ball hw_re
  have hEq := hU_conv.is_const_of_fderivWithin_eq_zero
    (fun z hz => (hU_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [fderivWithin_of_isOpen hU_open hz, (hU_deriv z hz).hasFDerivAt.fderiv]
      ext; simp)
    ⟨hw_ball, hw_re⟩ h3_mem
  have : L (3 : ℂ) - L₀ (3 : ℂ) = 0 := sub_eq_zero.mpr hL₀_3_eq
  rw [this] at hEq
  exact sub_eq_zero.mp hEq

private lemma log_g_bound_on_rect (hRH : RiemannHypothesis)
    (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0)
    (hPoly : ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K_ε > 0, ∀ R : ℝ, 4 ≤ R →
      let s₀ : ℝ := 1 / 2 + ε
      let M : ℝ := 4 * (R + 4) ^ 2 / ε + 4
      let c : ℂ := ((s₀ + M : ℝ) : ℂ)
      let Rad : ℝ := M + 3 * ε / 4
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L (ball c Rad) ∧
        L (s₀ : ℂ) = (Real.log (g (s₀ : ℂ)).re : ℂ) ∧
        (∀ z ∈ ball c Rad, HasDerivAt L (deriv g z / g z) z) ∧
        (∀ z ∈ ball c Rad, Complex.exp (L z) = g z) ∧
        (∀ z : ℂ, s₀ ≤ z.re → z.re ≤ s₀ + R → |z.im| ≤ R →
          z ∈ ball c Rad ∧ ‖L z‖ ≤ K_ε * (1 + Real.log (1 + R))) := by
  obtain ⟨C_g, hCg_pos, hg_poly⟩ := g_poly_bound hneg hPoly
  have hz_pos : 0 < -(riemannZeta (1 / 2 : ℂ)).re := by linarith
  have hz_eq : riemannZeta (1 / 2 : ℂ) = ((riemannZeta (1 / 2 : ℂ)).re : ℂ) :=
    Complex.ext rfl (by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, riemannZeta_real_im, Complex.ofReal_im])
  -- Bound on ‖Complex.log (2 * (1 - w) / ζ(1/2))‖ for w.re ≥ 2
  let C_lin : ℝ := |Real.log (2 / -(riemannZeta (1 / 2 : ℂ)).re)| + 12
  have hClin_pos : 0 < C_lin := by dsimp [C_lin]; positivity
  let C_hi : ℝ := max (Real.log C_g) 0 + 3 * Real.log 6 + 3
  have hChi_pos : 0 < C_hi := by dsimp [C_hi]; positivity
  let K_ε : ℝ := max (C_lin + 10) (8 * C_hi / ε + (C_lin + 10) * (8 / ε))
  have hKε_pos : 0 < K_ε := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K_ε, hKε_pos, fun R hR => ?_⟩
  intro s₀ M c Rad
  have hM_ge : 4 * (R + 4) ^ 2 / ε ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hRad_pos : 0 < Rad := by dsimp [Rad]; positivity
  have hre_ball : ∀ z ∈ ball c Rad, 1 / 2 < z.re := by
    intro z hz
    have hdist : ‖z - c‖ < Rad := by simpa [mem_ball, dist_eq_norm] using hz
    have hre1 : |z.re - (s₀ + M)| ≤ ‖z - c‖ := by
      have := Complex.abs_re_le_norm (z - c)
      simpa [c] using this
    dsimp [s₀, Rad] at hre1 hdist ⊢
    linarith [(abs_le.mp hre1).1]
  have hmem_box : ∀ z : ℂ, 1 / 2 + ε / 2 ≤ z.re → z.re ≤ s₀ + R + 4 → |z.im| ≤ R + 2 →
      z ∈ ball c Rad := by
    intro z hzlo hzhi hzim
    rw [mem_ball, dist_eq_norm]
    have hM_big : R + 4 < M := by
      have h1 : 1 ≤ (R + 4) / ε := by
        rw [le_div_iff₀ hε0]; linarith
      have h2 : (R + 4) ≤ 4 * (R + 4) ^ 2 / ε := by
        rw [le_div_iff₀ hε0]; nlinarith
      dsimp [M]; linarith
    have hdx_hi : |z.re - (s₀ + M)| ≤ M + ε / 2 := by
      rw [abs_le]
      dsimp [s₀] at hzlo hzhi ⊢
      constructor <;> linarith
    have hnorm_sq : ‖z - c‖ ^ 2 < Rad ^ 2 := by
      have hsq : ‖z - c‖ ^ 2 = (z.re - (s₀ + M)) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [c]; ring
      rw [hsq]
      have h1 : (z.re - (s₀ + M)) ^ 2 ≤ (M + ε / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx_hi 2
      have h2 : z.im ^ 2 ≤ (R + 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzim 2
      have h3 : (R + 2) ^ 2 < (M * ε / 2) := by
        have h4 : 2 * (R + 4) ^ 2 ≤ M * ε := by
          have := (div_le_iff₀ hε0).mp hM_ge
          nlinarith
        nlinarith
      dsimp [Rad]
      nlinarith
    nlinarith [norm_nonneg (z - c)]
  have hs₀_mem : (s₀ : ℂ) ∈ ball c Rad :=
    hmem_box (s₀ : ℂ) (by simp [s₀]; linarith) (by simp; linarith) (by simp; linarith)
  obtain ⟨L, hL_diff, hLs₀, hL_deriv, hL_exp⟩ := log_g_on_ball hRH hneg hRad_pos hre_ball hs₀_mem
  have hseg : ∀ x ∈ Set.Icc s₀ 3, (x : ℂ) ∈ ball c Rad := fun x hx =>
    hmem_box (x : ℂ) (by dsimp [s₀] at hx; rw [ofReal_re]; linarith [hx.1])
      (by dsimp [s₀] at hx ⊢; linarith [hx.2])
      (by rw [ofReal_im, abs_zero]; linarith)
  have hL_eq_gt2 : ∀ w ∈ ball c Rad, 2 < w.re →
      L w = Complex.log (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) + Complex.log (riemannZeta w) :=
    log_g_eq_principal_gt2 hneg (by dsimp [s₀]; linarith) hLs₀ hL_deriv hL_exp hseg
  -- Bound ‖L w‖ on {w ∈ ball c Rad | 2 < w.re ∧ ‖w‖ ≤ 2 * R + 6}
  have hL_gt2_bd : ∀ w ∈ ball c Rad, 2 < w.re → ‖w‖ ≤ 2 * R + 6 →
      ‖L w‖ ≤ (C_lin + 10) * (1 + Real.log (1 + R)) := by
    intro w hw_ball hw_re hw_norm
    rw [hL_eq_gt2 w hw_ball hw_re]
    have hlog_z := norm_log_riemannZeta_le_of_two_le_re hw_re.le
    have h1w_ge : 1 ≤ ‖1 - w‖ := by
      have := Complex.abs_re_le_norm (1 - w)
      have hre : (1 - w).re = 1 - w.re := by simp
      rw [hre] at this; linarith only [hw_re, (abs_le.mp this).1]
    have h1w_le : ‖1 - w‖ ≤ 2 * (1 + R) + 5 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le 1 w
        _ ≤ 1 + (2 * R + 6) := by rw [norm_one]; linarith only [hw_norm]
        _ = 2 * (1 + R) + 5 := by ring
    have h1w_le' : ‖1 - w‖ ≤ 4 * (1 + R) := by linarith only [h1w_le, hR]
    have hrat_norm : ‖2 * (1 - w) / riemannZeta (1 / 2 : ℂ)‖ =
        (2 / -(riemannZeta (1 / 2 : ℂ)).re) * ‖1 - w‖ := by
      have hzh_norm : ‖riemannZeta (1 / 2 : ℂ)‖ = -(riemannZeta (1 / 2 : ℂ)).re := by
        conv_lhs => rw [hz_eq]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
      rw [norm_div, norm_mul, Complex.norm_ofNat, hzh_norm]
      ring
    have hlog_lin : ‖Complex.log (2 * (1 - w) / riemannZeta (1 / 2 : ℂ))‖ ≤
        |Real.log (2 / -(riemannZeta (1 / 2 : ℂ)).re)| + Real.log 4 + Real.log (1 + R) + 4 := by
      have hlog_re : |Real.log ‖2 * (1 - w) / riemannZeta (1 / 2 : ℂ)‖| ≤
          |Real.log (2 / -(riemannZeta (1 / 2 : ℂ)).re)| + Real.log 4 + Real.log (1 + R) := by
        rw [hrat_norm, Real.log_mul (by positivity) (by linarith only [h1w_ge])]
        have h1 := abs_add_le (Real.log (2 / -(riemannZeta (1 / 2 : ℂ)).re)) (Real.log ‖1 - w‖)
        have h2 : |Real.log ‖1 - w‖| = Real.log ‖1 - w‖ := abs_of_nonneg (Real.log_nonneg h1w_ge)
        have h3 : Real.log ‖1 - w‖ ≤ Real.log (4 * (1 + R)) := Real.log_le_log (by linarith only [h1w_ge]) h1w_le'
        rw [Real.log_mul (by norm_num) (by linarith only [hR])] at h3
        linarith only [h1, h2, h3]
      have harg : |Complex.arg (2 * (1 - w) / riemannZeta (1 / 2 : ℂ))| ≤ 4 := by
        linarith only [Complex.abs_arg_le_pi (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)), Real.pi_lt_four]
      rw [Complex.log]
      calc ‖((Real.log ‖2 * (1 - w) / riemannZeta (1 / 2 : ℂ)‖ : ℝ) : ℂ) +
              ((Complex.arg (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) : ℝ) : ℂ) * I‖
          ≤ |Real.log ‖2 * (1 - w) / riemannZeta (1 / 2 : ℂ)‖| +
            |Complex.arg (2 * (1 - w) / riemannZeta (1 / 2 : ℂ))| := by
            have := norm_add_le ((Real.log ‖2 * (1 - w) / riemannZeta (1 / 2 : ℂ)‖ : ℝ) : ℂ)
              (((Complex.arg (2 * (1 - w) / riemannZeta (1 / 2 : ℂ)) : ℝ) : ℂ) * I)
            simpa [Complex.norm_real] using this
        _ ≤ _ := by linarith only [hlog_re, harg]
    have hlog4 : Real.log 4 ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlogR_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith only [hR])
    have htri := norm_add_le (Complex.log (2 * (1 - w) / riemannZeta (1 / 2 : ℂ))) (Complex.log (riemannZeta w))
    have habs_nn : 0 ≤ |Real.log (2 / -(riemannZeta (1 / 2 : ℂ)).re)| := abs_nonneg _
    dsimp [C_lin]
    nlinarith only [htri, hlog_lin, hlog_z, hlog4, hlogR_nn, habs_nn]
  -- Now prove the bound for all z in the rectangle [s₀, s₀ + R] × [-R, R]
  refine ⟨L, hL_diff, hLs₀, hL_deriv, hL_exp, fun z hzlo hzhi hzim => ?_⟩
  have hz_ball : z ∈ ball c Rad :=
    hmem_box z (by dsimp [s₀] at hzlo; linarith only [hzlo, hε0]) (by linarith only [hzhi]) (by linarith only [hzim])
  refine ⟨hz_ball, ?_⟩
  have hlogR_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith only [hR])
  by_cases hre25 : 5 / 2 ≤ z.re
  · have hz_norm : ‖z‖ ≤ 2 * R + 6 := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      have h2 : |z.re| = z.re := abs_of_nonneg (by linarith only [hre25])
      dsimp [s₀] at hzhi
      linarith only [h1, h2, hzhi, hzim, hε1, hR]
    have h1 := hL_gt2_bd z hz_ball (by linarith only [hre25]) hz_norm
    have hK : C_lin + 10 ≤ K_ε := le_max_left _ _
    nlinarith only [h1, hK, hlogR_nn]
  · push Not at hre25
    -- Fixed-radius Borel-Caratheodory on ball (5/2 + z.im * I) (2 - ε / 2)
    let c₂ : ℂ := ((5 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I
    let R₂ : ℝ := 2 - ε / 2
    have hR₂_pos : 0 < R₂ := by dsimp [R₂]; linarith only [hε1]
    have hball2_sub : ball c₂ R₂ ⊆ ball c Rad := by
      intro w hw
      have hd : ‖w - c₂‖ < R₂ := by simpa [mem_ball, dist_eq_norm] using hw
      have hre1 := (abs_le.mp ((Complex.abs_re_le_norm (w - c₂)).trans hd.le))
      have him1 := (abs_le.mp ((Complex.abs_im_le_norm (w - c₂)).trans hd.le))
      simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, c₂] at hre1 him1
      apply hmem_box w
      · dsimp [R₂] at hre1; linarith only [hre1.1]
      · dsimp [s₀, R₂] at hre1 ⊢; linarith only [hre1.2, hε0, hR]
      · dsimp [R₂] at him1; rw [abs_le]
        constructor <;> linarith only [him1.1, him1.2, (abs_le.mp hzim).1, (abs_le.mp hzim).2, hε0]
    have hc₂_ball : c₂ ∈ ball c Rad := hball2_sub (mem_ball_self hR₂_pos)
    have hc₂_norm : ‖c₂‖ ≤ 2 * R + 6 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im c₂
      have hre : c₂.re = 5 / 2 := by simp [c₂]
      have him : c₂.im = z.im := by simp [c₂]
      rw [hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] at h1
      linarith only [h1, hzim, hR]
    have hLc₂_bd : ‖L c₂‖ ≤ (C_lin + 10) * (1 + Real.log (1 + R)) :=
      hL_gt2_bd c₂ hc₂_ball (by simp [c₂]; norm_num) hc₂_norm
    let M_re : ℝ := C_hi * (1 + Real.log (1 + R))
    have hMre_pos : 0 < M_re := by dsimp [M_re]; positivity
    have hre_le : ∀ w ∈ ball (0 : ℂ) R₂, (L (c₂ + w)).re ≤ M_re := by
      intro w hw
      have hcw_b2 : c₂ + w ∈ ball c₂ R₂ := by simpa [mem_ball, dist_eq_norm] using hw
      have hcw_ball : c₂ + w ∈ ball c Rad := hball2_sub hcw_b2
      have hcw_re : 1 / 2 ≤ (c₂ + w).re := (hre_ball _ hcw_ball).le
      have hcw_norm : 1 + ‖c₂ + w‖ ≤ 6 * (1 + R) := by
        have hd : ‖w‖ < R₂ := by simpa [mem_ball_zero_iff] using hw
        have h1 : ‖c₂ + w‖ ≤ ‖c₂‖ + ‖w‖ := norm_add_le c₂ w
        have h2 : ‖c₂‖ ≤ 5 / 2 + R := by
          have := Complex.norm_le_abs_re_add_abs_im c₂
          have hre : c₂.re = 5 / 2 := by simp [c₂]
          have him : c₂.im = z.im := by simp [c₂]
          rw [hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] at this
          linarith only [this, hzim]
        dsimp [R₂] at hd; linarith only [h1, h2, hd, hε0, hR]
      have hg_pos : 0 < ‖g (c₂ + w)‖ := by
        rw [← hL_exp (c₂ + w) hcw_ball, Complex.norm_exp]; exact Real.exp_pos _
      have hLre : (L (c₂ + w)).re = Real.log ‖g (c₂ + w)‖ := by
        rw [← hL_exp (c₂ + w) hcw_ball, Complex.norm_exp, Real.log_exp]
      rw [hLre]
      have hg_le : ‖g (c₂ + w)‖ ≤ C_g * (6 * (1 + R)) ^ 3 :=
        (hg_poly (c₂ + w) hcw_re).trans (by gcongr)
      calc Real.log ‖g (c₂ + w)‖
          ≤ Real.log (C_g * (6 * (1 + R)) ^ 3) := Real.log_le_log hg_pos hg_le
        _ = Real.log C_g + 3 * (Real.log 6 + Real.log (1 + R)) := by
            rw [Real.log_mul hCg_pos.ne' (by positivity), Real.log_pow,
              Real.log_mul (by norm_num) (by linarith only [hR])]
            push_cast; ring
        _ ≤ C_hi * (1 + Real.log (1 + R)) := by
            dsimp [C_hi]
            have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
            nlinarith only [hlog6, hlogR_nn, le_max_left (Real.log C_g) 0, le_max_right (Real.log C_g) 0]
    have hshift_diff : DifferentiableOn ℂ (fun w => L (c₂ + w)) (ball (0 : ℂ) R₂) := by
      intro w hw
      have hcw : c₂ + w ∈ ball c Rad := hball2_sub (by simpa [mem_ball, dist_eq_norm] using hw)
      exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        ((differentiableAt_const c₂).add differentiableAt_id)).differentiableWithinAt
    have hzc_norm : ‖z - c₂‖ ≤ 2 - ε := by
      have hsub : z - c₂ = ((z.re - 5 / 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [c₂]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hre25])]
      dsimp [s₀] at hzlo; linarith only [hzlo]
    have hzc_mem : z - c₂ ∈ ball (0 : ℂ) R₂ := by
      rw [mem_ball_zero_iff]; dsimp [R₂]; linarith only [hzc_norm, hε0]
    have hB := Complex.borelCaratheodory hMre_pos hshift_diff hre_le hR₂_pos hzc_mem
    have hcz : c₂ + (z - c₂) = z := by ring
    rw [hcz, add_zero] at hB
    have hden_ge : ε / 2 ≤ R₂ - ‖z - c₂‖ := by dsimp [R₂]; linarith only [hzc_norm]
    have hden_pos : 0 < R₂ - ‖z - c₂‖ := by linarith only [hden_ge, hε0]
    have ht1 : 2 * M_re * ‖z - c₂‖ / (R₂ - ‖z - c₂‖) ≤ (8 * C_hi / ε) * (1 + Real.log (1 + R)) := by
      have hnum : 2 * M_re * ‖z - c₂‖ ≤ 2 * M_re * 2 := by gcongr; linarith only [hzc_norm, hε0]
      have hdiv : 2 * M_re * ‖z - c₂‖ / (R₂ - ‖z - c₂‖) ≤ (2 * M_re * 2) / (ε / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      have h8 : (2 * M_re * 2) / (ε / 2) = (8 * C_hi / ε) * (1 + Real.log (1 + R)) := by
        dsimp [M_re]; ring
      linarith only [hdiv, h8]
    have ht2 : ‖L c₂‖ * (R₂ + ‖z - c₂‖) / (R₂ - ‖z - c₂‖) ≤
        ((C_lin + 10) * (8 / ε)) * (1 + Real.log (1 + R)) := by
      have hsum_le : R₂ + ‖z - c₂‖ ≤ 4 := by dsimp [R₂]; linarith only [hzc_norm, hε0]
      have hnum : ‖L c₂‖ * (R₂ + ‖z - c₂‖) ≤ ((C_lin + 10) * (1 + Real.log (1 + R))) * 4 :=
        mul_le_mul hLc₂_bd hsum_le (by positivity) (by positivity)
      have hdiv : ‖L c₂‖ * (R₂ + ‖z - c₂‖) / (R₂ - ‖z - c₂‖) ≤
          (((C_lin + 10) * (1 + Real.log (1 + R))) * 4) / (ε / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      have h8 : (((C_lin + 10) * (1 + Real.log (1 + R))) * 4) / (ε / 2) =
          ((C_lin + 10) * (8 / ε)) * (1 + Real.log (1 + R)) := by ring
      linarith only [hdiv, h8]
    have hK_ge : 8 * C_hi / ε + (C_lin + 10) * (8 / ε) ≤ K_ε := le_max_right _ _
    have hsum := hB.trans (add_le_add ht1 ht2)
    nlinarith only [hsum, hK_ge, hlogR_nn]

/-! ## Section 4: Rectangle Cauchy identity on `Re s = 1/2 + ε` -/

private lemma differentiableOn_slope {f : ℂ → ℂ} {s : Set ℂ} {c : ℂ}
    (hs : s ∈ 𝓝 c) (hf : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fun z => if z = c then deriv f c else (f z - f c) / (z - c)) s := by
  let q : ℂ → ℂ := fun z => if z = c then deriv f c else (f z - f c) / (z - c)
  have hdiff_compl : DifferentiableOn ℂ q (s \ {c}) := by
    intro z hz
    have hzc : z ≠ c := by simpa using hz.2
    have hev : q =ᶠ[𝓝[s \ {c}] z] fun w => (f w - f c) / (w - c) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hzc)] with w hw
      dsimp [q]; rw [if_neg (Set.mem_compl_singleton_iff.mp hw)]
    have hd : DifferentiableWithinAt ℂ (fun w => (f w - f c) / (w - c)) (s \ {c}) z :=
      ((hf z hz.1).mono sdiff_subset |>.sub (differentiableWithinAt_const (f c))).div
        (differentiableWithinAt_id.sub (differentiableWithinAt_const c)) (sub_ne_zero.mpr hzc)
    exact hd.congr_of_eventuallyEq hev (by dsimp [q]; rw [if_neg hzc])
  have hcont_c : ContinuousAt q c := by
    apply continuousAt_of_tendsto_nhdsWithin_compl
    have hderiv : HasDerivAt f (deriv f c) c := (hf.differentiableAt hs).hasDerivAt
    have hsl := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hqc : q c = deriv f c := by dsimp [q]; rw [if_pos rfl]
    rw [hqc]
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzc : z ≠ c := hz
    dsimp [q]; rw [if_neg hzc, slope_def_field]
  exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp ⟨hdiff_compl, hcont_c⟩

private lemma outer_rect_inv_integral {R : ℝ} (hR : 0 < R) :
    ((∫ x in (0 : ℝ)..R, ((x : ℂ) - (R : ℂ) * I)⁻¹) -
      (∫ x in (0 : ℝ)..R, ((x : ℂ) + (R : ℂ) * I)⁻¹) +
      I • (∫ y in (-R)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹)) = (Real.pi : ℂ) * I := by
  -- Evaluate top - bottom: ∫_0^R (1/(x - iR) - 1/(x + iR)) dx = ∫_0^R (2iR)/(x^2 + R^2) dx = (pi/2) * I
  have hbot_cont : ContinuousOn (fun x : ℝ => ((x : ℂ) - (R : ℂ) * I)⁻¹) (Set.uIcc 0 R) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun x _ h => ?_
    have him := congrArg Complex.im h
    simp at him; linarith
  have htop_cont : ContinuousOn (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) (Set.uIcc 0 R) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun x _ h => ?_
    have him := congrArg Complex.im h
    simp at him; linarith
  have hright_cont : ContinuousOn (fun y : ℝ => ((R : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-R) R) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y _ h => ?_
    have hre := congrArg Complex.re h
    simp at hre; linarith
  have harctan_int : ∫ x in (0 : ℝ)..R, R / (x ^ 2 + R ^ 2) = Real.pi / 4 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => Real.arctan (t / R)) (R / (x ^ 2 + R ^ 2)) x := by
      intro x _
      have h1 := (Real.hasDerivAt_arctan (x / R)).comp x ((hasDerivAt_id x).div_const R)
      have hs : 1 / (1 + (x / R) ^ 2) * (1 / R) = R / (x ^ 2 + R ^ 2) := by
        have hden : x ^ 2 + R ^ 2 ≠ 0 := (by positivity : 0 < x ^ 2 + R ^ 2).ne'
        have hden2 : 1 + (x / R) ^ 2 ≠ 0 := (by positivity : 0 < 1 + (x / R) ^ 2).ne'
        field_simp [hR.ne', hden, hden2]; ring
      simpa [Function.comp_def] using h1.congr_deriv hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((ContinuousOn.div continuousOn_const (by fun_prop) fun x _ => by positivity).intervalIntegrable)]
    rw [div_self hR.ne', zero_div, Real.arctan_one, Real.arctan_zero, sub_zero]
  have hbt : (∫ x in (0 : ℝ)..R, ((x : ℂ) - (R : ℂ) * I)⁻¹) -
      (∫ x in (0 : ℝ)..R, ((x : ℂ) + (R : ℂ) * I)⁻¹) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub hbot_cont.intervalIntegrable htop_cont.intervalIntegrable]
    have hpt : ∀ x : ℝ, ((x : ℂ) - (R : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        ((2 * (R / (x ^ 2 + R ^ 2)) : ℝ) : ℂ) * I := by
      intro x
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hden : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        have hpos : (0 : ℝ) < x ^ 2 + R ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      push_cast
      field_simp [h1, h2, hden]
      ring_nf; simp
    simp_rw [hpt, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, harctan_int]
    push_cast; ring
  have hright : I • (∫ y in (-R)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    have hpt : ∀ y : ℝ, ((R : ℂ) + (y : ℂ) * I)⁻¹ =
        ((R / (y ^ 2 + R ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + R ^ 2) : ℝ) : ℂ) * I := by
      intro y
      have h1 : (R : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hden : (y : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        have hpos : (0 : ℝ) < y ^ 2 + R ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      push_cast; field_simp [h1, hden]; ring_nf; simp [Complex.I_sq]
    simp_rw [hpt]
    have hc1 : ContinuousOn (fun y : ℝ => ((R / (y ^ 2 + R ^ 2) : ℝ) : ℂ)) (Set.uIcc (-R) R) :=
      Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_const.div (by fun_prop) fun y _ => by positivity) (mapsTo_univ _ _)
    have hc2 : ContinuousOn (fun y : ℝ => ((-y / (y ^ 2 + R ^ 2) : ℝ) : ℂ) * I) (Set.uIcc (-R) R) :=
      (Complex.continuous_ofReal.continuousOn.comp
        ((by fun_prop : Continuous fun y : ℝ => -y).continuousOn.div (by fun_prop)
          fun y _ => by positivity) (mapsTo_univ _ _)).mul continuousOn_const
    rw [intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hodd : ∫ y in (-R)..R, -y / (y ^ 2 + R ^ 2) = 0 := by
      have h := intervalIntegral.integral_comp_neg (fun y : ℝ => -y / (y ^ 2 + R ^ 2)) (a := -R) (b := R)
      rw [neg_neg] at h
      have hneg : ∀ y : ℝ, -(-y) / ((-y) ^ 2 + R ^ 2) = -(-y / (y ^ 2 + R ^ 2)) := by intro y; ring
      simp_rw [hneg] at h
      rw [intervalIntegral.integral_neg] at h
      linarith
    have heven : ∫ y in (-R)..R, R / (y ^ 2 + R ^ 2) = Real.pi / 2 := by
      have h1 : ∫ y in (-R)..(0 : ℝ), R / (y ^ 2 + R ^ 2) = ∫ y in (0 : ℝ)..R, R / (y ^ 2 + R ^ 2) := by
        have h := intervalIntegral.integral_comp_neg (fun y : ℝ => R / (y ^ 2 + R ^ 2)) (a := -R) (b := 0)
        rw [neg_neg, neg_zero] at h
        have heq : ∀ y : ℝ, R / ((-y) ^ 2 + R ^ 2) = R / (y ^ 2 + R ^ 2) := by intro y; ring
        simp_rw [heq] at h; exact h
      have hcont : Continuous (fun y : ℝ => R / (y ^ 2 + R ^ 2)) :=
        continuous_const.div (by fun_prop) fun y => by positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R), h1, harctan_int]
      ring
    rw [hodd, heven, smul_eq_mul]
    push_cast; ring
  rw [hbt, hright]; push_cast; ring

private lemma log_one_add_sq_div_sq_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) * (1 / t ^ 2)) (Set.Ioi 0) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) * (1 / t ^ 2) =
      Real.pi / (2 * a) := by
  let f : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) * (1 / t ^ 2)
  let F : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) / t + (1 / a) * Real.arctan (t / a)
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t => by
    dsimp [f]
    have h1 : 0 ≤ Real.log (1 + t ^ 2 / a ^ 2) := Real.log_nonneg (by linarith [div_nonneg (sq_nonneg t) (sq_nonneg a)])
    positivity
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hden_pos : 0 < 1 + t ^ 2 / a ^ 2 := by positivity
    have hd_arg : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / a ^ 2) (2 * t / a ^ 2) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const (a ^ 2)).const_add 1
      have hs : (↑(2 : ℕ) * t ^ (2 - 1)) / a ^ 2 = 2 * t / a ^ 2 := by push_cast; ring
      rwa [hs] at h1
    have hd_log : HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * Real.log (1 + s ^ 2 / a ^ 2))
        (-(1 / 2 : ℝ) * ((2 * t / a ^ 2) / (1 + t ^ 2 / a ^ 2))) t :=
      (hd_arg.log hden_pos.ne').const_mul _
    have hd_div := hd_log.div (hasDerivAt_id t) ht0
    have hd_atan : HasDerivAt (fun s : ℝ => (1 / a) * Real.arctan (s / a))
        ((1 / a) * (1 / (1 + (t / a) ^ 2) * (1 / a))) t := by
      have h1 := (Real.hasDerivAt_arctan (t / a)).comp t ((hasDerivAt_id t).div_const a)
      simpa [Function.comp_def] using h1.const_mul (1 / a)
    have hsum := hd_div.add hd_atan
    have hsimp : (-(1 / 2 : ℝ) * (2 * t / a ^ 2 / (1 + t ^ 2 / a ^ 2)) * t -
        -(1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) * 1) / t ^ 2 +
        1 / a * (1 / (1 + (t / a) ^ 2) * (1 / a)) = f t := by
      dsimp [f]
      have hta : 1 + (t / a) ^ 2 = 1 + t ^ 2 / a ^ 2 := by ring
      have hta_ne : 1 + t ^ 2 / a ^ 2 ≠ 0 := hden_pos.ne'
      rw [hta]
      field_simp [ht0, ha.ne', hta_ne]
      ring
    exact hsum.congr_deriv hsimp
  have hF_zero : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        have h : Tendsto (fun t : ℝ => (1 / (2 * a ^ 2)) * t) (𝓝[>] 0) (𝓝 ((1 / (2 * a ^ 2)) * 0)) :=
          tendsto_const_nhds.mul (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
        rw [mul_zero] at h; exact h)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos ht_pos, abs_of_nonneg (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg t) (sq_nonneg a)]))]
      have hlog : Real.log (1 + t ^ 2 / a ^ 2) ≤ t ^ 2 / a ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2 / a ^ 2)]
      have hstep : (1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) / t ≤ (1 / 2 : ℝ) * (t ^ 2 / a ^ 2) / t := by gcongr
      calc (1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) / t ≤ (1 / 2 : ℝ) * (t ^ 2 / a ^ 2) / t := hstep
        _ = 1 / (2 * a ^ 2) * t := by field_simp [ht_pos.ne', ha.ne']
    have h2 : Tendsto (fun t : ℝ => (1 / a) * Real.arctan (t / a)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => (1 / a) * Real.arctan (t / a)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd
  have hF_top : Tendsto F atTop (𝓝 (Real.pi / (2 * a))) := by
    have h1 : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) / t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := 2 * (1 + 1 / a)) |>.div_atTop tendsto_sqrt_atTop)
      filter_upwards [eventually_ge_atTop (max 1 a)] with t ht
      have ht1 : 1 ≤ t := (le_max_left 1 a).trans ht
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos ht_pos, abs_of_nonneg (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg t) (sq_nonneg a)]))]
      have hlog : Real.log (1 + t ^ 2 / a ^ 2) ≤ 4 * (1 + 1 / a) * Real.sqrt t := by
        have hle : 1 + t ^ 2 / a ^ 2 ≤ ((1 + 1 / a) * t) ^ 2 := by
          have : 1 ≤ t ^ 2 := by nlinarith
          have h1a : 1 + 1 / a ^ 2 ≤ (1 + 1 / a) ^ 2 := by
            have : (1 + 1 / a) ^ 2 = 1 + 2 / a + 1 / a ^ 2 := by ring
            have : 0 < 2 / a := by positivity
            linarith
          calc 1 + t ^ 2 / a ^ 2 ≤ t ^ 2 + t ^ 2 / a ^ 2 := by linarith
            _ = t ^ 2 * (1 + 1 / a ^ 2) := by ring
            _ ≤ t ^ 2 * (1 + 1 / a) ^ 2 := mul_le_mul_of_nonneg_left h1a (sq_nonneg t)
            _ = ((1 + 1 / a) * t) ^ 2 := by ring
        have hl1 : Real.log (1 + t ^ 2 / a ^ 2) ≤ 2 * Real.log ((1 + 1 / a) * t) := by
          calc Real.log (1 + t ^ 2 / a ^ 2) ≤ Real.log (((1 + 1 / a) * t) ^ 2) :=
                Real.log_le_log (by positivity) hle
            _ = 2 * Real.log ((1 + 1 / a) * t) := by rw [Real.log_pow]; push_cast; ring
        have hl2 : Real.log ((1 + 1 / a) * t) ≤ 2 * (1 + 1 / a) * Real.sqrt t := by
          have hsq : Real.log (Real.sqrt ((1 + 1 / a) * t)) ≤ Real.sqrt ((1 + 1 / a) * t) := by
            linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < (1 + 1 / a) * t))]
          have h2 : Real.log ((1 + 1 / a) * t) = 2 * Real.log (Real.sqrt ((1 + 1 / a) * t)) := by
            rw [Real.log_sqrt (by positivity)]; ring
          have h3 : Real.sqrt (1 + 1 / a) ≤ 1 + 1 / a := by
            rw [Real.sqrt_le_left (by positivity)]
            have : 1 ≤ 1 + 1 / a := by linarith [show 0 < 1 / a by positivity]
            nlinarith
          have h4 : Real.sqrt ((1 + 1 / a) * t) ≤ (1 + 1 / a) * Real.sqrt t := by
            rw [Real.sqrt_mul (by positivity)]; exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg t)
          linarith
        linarith
      calc (1 / 2 : ℝ) * Real.log (1 + t ^ 2 / a ^ 2) / t
          ≤ (1 / 2 : ℝ) * (4 * (1 + 1 / a) * Real.sqrt t) / t := by gcongr
        _ = 2 * (1 + 1 / a) / Real.sqrt t := by
            have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
            field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
            nlinarith [hsq]
    have h2 : Tendsto (fun t : ℝ => (1 / a) * Real.arctan (t / a)) atTop (𝓝 ((1 / a) * (Real.pi / 2))) := by
      have hdiv : Tendsto (fun t : ℝ => t / a) atTop atTop :=
        Filter.Tendsto.atTop_div_const ha tendsto_id
      exact tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv)
    have hsum := h1.add h2
    have hval : (0 : ℝ) + (1 / a) * (Real.pi / 2) = Real.pi / (2 * a) := by ring
    rwa [hval] at hsum
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hden : 1 + t ^ 2 / a ^ 2 ≠ 0 := (by positivity : 0 < 1 + t ^ 2 / a ^ 2).ne'
    dsimp [f]
    exact (((continuousAt_const.mul ((continuousAt_const.add ((continuousAt_id.pow 2).div_const _)).log hden)).mul
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)))).continuousWithinAt
  have hint_ab : ∀ b c : ℝ, 0 < b → b ≤ c → ∫ t in b..c, f t = F c - F b := by
    intro b c hb hbc
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hbc] at ht
      exact hF_deriv t (lt_of_lt_of_le hb ht.1)
    · exact (hf_cont.mono (by rw [Set.uIcc_of_le hbc]; intro t ht; exact lt_of_lt_of_le hb ht.1)).intervalIntegrable
  have hF_mono : MonotoneOn F (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hF_deriv t (interior_subset ht)).deriv]; exact hf_nn t)
  have hint_0_R : ∀ R : ℝ, 0 < R → IntegrableOn f (Set.Ioc 0 R) volume ∧
      ∫ t in Set.Ioc 0 R, f t = F R := by
    intro R hR
    have hlim : Tendsto (fun b : ℝ => ∫ t in b..R, f t) (𝓝[>] 0) (𝓝 (F R - 0)) := by
      have hsub := tendsto_const_nhds (x := F R) |>.sub hF_zero
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with b hb
      exact (hint_ab b R hb.1 hb.2.le).symm
    rw [sub_zero] at hlim
    have ha_tend : Tendsto (fun n : ℕ => R / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hint : IntegrableOn f (Set.Ioc 0 R) volume := by
      refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := F R)
        (l := atTop) (a := fun n : ℕ => R / ((n + 2 : ℕ) : ℝ)) (b := fun _ : ℕ => R)
        (fun n => ?_) ha_tend tendsto_const_nhds ?_
      · have han_pos : 0 < R / ((n + 2 : ℕ) : ℝ) := by positivity
        have han_le : R / ((n + 2 : ℕ) : ℝ) ≤ R :=
          div_le_self hR.le (by exact_mod_cast (by omega : 1 ≤ n + 2))
        exact (hf_cont.mono fun t ht => by
          simp only [Set.mem_Icc, Set.mem_Ioi] at ht ⊢; linarith [ht.1]).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      · refine Filter.Eventually.of_forall fun n => ?_
        have han_pos : 0 < R / ((n + 2 : ℕ) : ℝ) := by positivity
        have han_le : R / ((n + 2 : ℕ) : ℝ) ≤ R :=
          div_le_self hR.le (by exact_mod_cast (by omega : 1 ≤ n + 2))
        have hnn : ∀ t ∈ Set.Ioc (R / ((n + 2 : ℕ) : ℝ)) R, ‖f t‖ = f t := fun t _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn t)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hnn,
          ← intervalIntegral.integral_of_le han_le, hint_ab _ R han_pos han_le]
        have hFb_nn : 0 ≤ F (R / ((n + 2 : ℕ) : ℝ)) := by
          have hle : ∀ x ∈ Set.Ioo (0 : ℝ) (R / ((n + 2 : ℕ) : ℝ)), F x ≤ F (R / ((n + 2 : ℕ) : ℝ)) :=
            fun x hx => hF_mono hx.1 han_pos hx.2.le
          exact le_of_tendsto hF_zero (by filter_upwards [Ioo_mem_nhdsGT han_pos] with x hx; exact hle x hx)
        linarith
    refine ⟨hint, ?_⟩
    have h1 : Tendsto (fun b : ℝ => ∫ t in b..R, f t) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioc 0 R, f t)) := by
      have hdom : Tendsto (fun b : ℝ => ∫ t in Set.Ioc 0 R, (Set.Ioc b R).indicator f t)
          (𝓝[>] 0) (𝓝 (∫ t in Set.Ioc 0 R, f t)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖) ?_ ?_ hint.norm ?_
        · exact Filter.Eventually.of_forall fun b => hint.aestronglyMeasurable.indicator measurableSet_Ioc
        · exact Filter.Eventually.of_forall fun b => Filter.Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioc b R
            · simp [ht]
            · simp [ht]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT ht.1] with b hb
          rw [Set.indicator_of_mem (show t ∈ Set.Ioc b R from ⟨hb.2, ht.2⟩)]
      refine hdom.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with b hb
      rw [intervalIntegral.integral_of_le hb.2.le, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hb.1.le)]
    exact tendsto_nhds_unique h1 hlim
  have hint_all : IntegrableOn f (Set.Ioi 0) volume := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.pi / (2 * a)) 0
      (l := atTop) (b := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (fun n => (hint_0_R ((n + 1 : ℕ) : ℝ) (by positivity)).1)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    have hR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ), ‖f t‖ = f t := fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn t)]
    rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hnn,
      (hint_0_R _ hR).2]
    exact ge_of_tendsto hF_top (by filter_upwards [eventually_ge_atTop ((n + 1 : ℕ) : ℝ)] with x hx; exact hF_mono hR (lt_of_lt_of_le hR hx) hx)
  refine ⟨hint_all, ?_⟩
  have hlim1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint_all tendsto_id
  have hlim2 : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, f t) atTop (𝓝 (Real.pi / (2 * a))) := by
    refine hF_top.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le hR.le, (hint_0_R R hR).2]
  exact tendsto_nhds_unique hlim1 hlim2

private lemma abs_log_div_le (a b : ℝ) :
    |Real.log (a / b)| ≤ |Real.log a| + |Real.log b| := by
  by_cases ha : a = 0
  · subst ha; simp [Real.log_zero]
  · by_cases hb : b = 0
    · subst hb; simp [Real.log_zero]
    · rw [Real.log_div ha hb]; exact abs_sub _ _

private lemma zeta_tail_integrable_and_bound
    (hL1 : ∃ C > 0, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ T : ℝ, 4 ≤ T →
      IntegrableOn (fun t : ℝ => |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖|)
        (Set.Icc T (T + 1)) volume ∧
      ∫ t in Set.Icc T (T + 1), |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤ C * Real.log T) :
    ∃ C_tail > 0, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ N : ℕ, 4 ≤ N →
      IntegrableOn (fun t : ℝ =>
          Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (σ : ℂ)‖) * (1 / t ^ 2))
        (Set.Ioi (N : ℝ)) volume ∧
      ∫ t in Set.Ioi (N : ℝ),
          |Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (σ : ℂ)‖) * (1 / t ^ 2)| ≤
        C_tail * (1 + |Real.log ‖riemannZeta (σ : ℂ)‖|) / Real.sqrt (N : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := hL1
  refine ⟨4 * (2 * C + 1), by positivity, fun σ hσ0 hσ1 N hN => ?_⟩
  let h_z : ℝ → ℝ := fun t =>
    Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (σ : ℂ)‖) * (1 / t ^ 2)
  let B : ℝ := |Real.log ‖riemannZeta (σ : ℂ)‖|
  have hB_nn : 0 ≤ B := abs_nonneg _
  let s : ℕ → Set ℝ := fun k => Set.Ioc ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ)
  have hunion : Set.Ioi (N : ℝ) = ⋃ k : ℕ, s k := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, s, Set.mem_Ioc]
    constructor
    · intro ht
      have hN_lt_ceil : N < Nat.ceil t := Nat.lt_ceil.mpr ht
      refine ⟨Nat.ceil t - (N + 1), ?_, ?_⟩
      · have hcast : ((N + (Nat.ceil t - (N + 1)) : ℕ) : ℝ) = ((Nat.ceil t - 1 : ℕ) : ℝ) := by
          congr 1; omega
        rw [hcast]
        by_contra hle
        push Not at hle
        have hle' : Nat.ceil t ≤ Nat.ceil t - 1 := Nat.ceil_le.mpr hle
        omega
      · have hcast : ((N + (Nat.ceil t - (N + 1)) + 1 : ℕ) : ℝ) = (Nat.ceil t : ℝ) := by
          congr 1; omega
        rw [hcast]
        exact Nat.le_ceil t
    · rintro ⟨k, hk1, _⟩
      have hle : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N k
      linarith
  have hmeas_s : ∀ k : ℕ, MeasurableSet (s k) := fun _ => measurableSet_Ioc
  have hdisj_s : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    simp only [s, Set.mem_Ioc] at hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((N + i + 1 : ℕ) : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (by omega : N + i + 1 ≤ N + j)
      linarith
    · have : ((N + j + 1 : ℕ) : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast (by omega : N + j + 1 ≤ N + i)
      linarith
  -- Telescoping upper bound per block
  let u : ℕ → ℝ := fun k =>
    2 * (2 * C + 1) * (1 + B) * (1 / Real.sqrt ((N - 1 + k : ℕ) : ℝ) - 1 / Real.sqrt ((N + k : ℕ) : ℝ))
  have hu_hasSum : HasSum u (2 * (2 * C + 1) * (1 + B) / Real.sqrt ((N - 1 : ℕ) : ℝ)) := by
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n,
        (1 / Real.sqrt ((N - 1 + k : ℕ) : ℝ) - 1 / Real.sqrt ((N + k : ℕ) : ℝ)) =
        1 / Real.sqrt ((N - 1 : ℕ) : ℝ) - 1 / Real.sqrt ((N - 1 + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : N - 1 + (m + 1) = N + m := by omega
        rw [heq]; ring
    have hu_nn : ∀ k : ℕ, 0 ≤ u k := by
      intro k
      dsimp [u]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      have hpos : 0 < Real.sqrt ((N - 1 + k : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N - 1 + k))
      have hle : Real.sqrt ((N - 1 + k : ℕ) : ℝ) ≤ Real.sqrt ((N + k : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N - 1 + k ≤ N + k))
      exact one_div_le_one_div_of_le hpos hle
    rw [hasSum_iff_tendsto_nat_of_nonneg hu_nn]
    have hsum_eq : (fun n : ℕ => ∑ k ∈ Finset.range n, u k) =
        fun n : ℕ => 2 * (2 * C + 1) * (1 + B) *
          (1 / Real.sqrt ((N - 1 : ℕ) : ℝ) - 1 / Real.sqrt ((N - 1 + n : ℕ) : ℝ)) := by
      ext n
      dsimp [u]
      rw [← Finset.mul_sum, htele n]
    rw [hsum_eq]
    have htend0 : Tendsto (fun n : ℕ => 1 / Real.sqrt ((N - 1 + n : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hcast : Tendsto (fun n : ℕ => ((N - 1 + n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat (N - 1)).congr fun n => Nat.add_comm n (N - 1))
      exact tendsto_sqrt_atTop.comp hcast
    have hgoal := (tendsto_const_nhds (x := 1 / Real.sqrt ((N - 1 : ℕ) : ℝ)).sub htend0).const_mul (2 * (2 * C + 1) * (1 + B))
    have hval : 2 * (2 * C + 1) * (1 + B) * (1 / Real.sqrt ((N - 1 : ℕ) : ℝ) - 0) =
        2 * (2 * C + 1) * (1 + B) / Real.sqrt ((N - 1 : ℕ) : ℝ) := by ring
    rwa [hval] at hgoal
  -- Integrability and bound on each unit block s k
  have hblock : ∀ k : ℕ, IntegrableOn h_z (s k) volume ∧ ∫ t in s k, ‖h_z t‖ ≤ u k := by
    intro k
    let T : ℝ := ((N + k : ℕ) : ℝ)
    have hT4 : 4 ≤ T := by dsimp [T]; exact_mod_cast (by omega : 4 ≤ N + k)
    have hT_pos : 0 < T := by linarith
    have hs_eq : s k = Set.Ioc T (T + 1) := by dsimp [s, T]; push_cast; rfl
    obtain ⟨hL1_int, hL1_le⟩ := hC σ hσ0 hσ1 T hT4
    have hdom_int : IntegrableOn (fun t : ℝ => (|Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| + B) / T ^ 2)
        (s k) volume := by
      rw [hs_eq]
      exact ((hL1_int.mono_set Set.Ioc_subset_Icc_self).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const (T ^ 2)
    have hmeas : AEStronglyMeasurable h_z (volume.restrict (s k)) := by
      have hcont_zeta : ContinuousOn (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) (s k) := by
        intro t ht
        rw [hs_eq] at ht
        have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.im h; simp at this; linarith [ht.1]
        have hc_line : ContinuousAt (fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) t := by fun_prop
        exact ((differentiableAt_riemannZeta hne1).continuousAt.comp
          (f := fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) hc_line).continuousWithinAt
      exact ((Real.measurable_log.comp_aemeasurable
        ((hcont_zeta.aestronglyMeasurable measurableSet_Ioc).aemeasurable.norm.div_const _)).mul
        (by fun_prop : Measurable fun t : ℝ => 1 / t ^ 2).aemeasurable).aestronglyMeasurable
    have hpt_le : ∀ t ∈ s k, ‖h_z t‖ ≤ (|Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| + B) / T ^ 2 := by
      intro t ht
      rw [hs_eq] at ht
      rw [Real.norm_eq_abs]
      dsimp [h_z]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ 2)]
      have hlog_le := abs_log_div_le ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ‖riemannZeta (σ : ℂ)‖
      have hinv_le : 1 / t ^ 2 ≤ 1 / T ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1])
      calc |Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (σ : ℂ)‖)| * (1 / t ^ 2)
          ≤ (|Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| + B) * (1 / T ^ 2) := by
            gcongr
        _ = (|Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| + B) / T ^ 2 := by ring
    have hint_k : IntegrableOn h_z (s k) volume :=
      hdom_int.mono' hmeas ((ae_restrict_iff' (hmeas_s k)).mpr (ae_of_all _ hpt_le))
    refine ⟨hint_k, ?_⟩
    have hint_le : ∫ t in s k, ‖h_z t‖ ≤ (C * Real.log T + B) / T ^ 2 := by
      calc ∫ t in s k, ‖h_z t‖
          ≤ ∫ t in s k, (|Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| + B) / T ^ 2 := by
            refine MeasureTheory.setIntegral_mono_on hint_k.norm hdom_int (hmeas_s k) hpt_le
        _ = (∫ t in s k, (|Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| + B)) / T ^ 2 :=
            MeasureTheory.integral_div _ _
        _ = ((∫ t in s k, |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖|) + ∫ _ in s k, B) / T ^ 2 := by
            congr 1
            rw [hs_eq]
            exact MeasureTheory.integral_add (hL1_int.mono_set Set.Ioc_subset_Icc_self)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        _ ≤ (C * Real.log T + B) / T ^ 2 := by
            gcongr
            · rw [hs_eq]
              have hsub : ∫ t in Set.Ioc T (T + 1), |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤
                  ∫ t in Set.Icc T (T + 1), |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| :=
                MeasureTheory.setIntegral_mono_set hL1_int
                  (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ Set.Ioc_subset_Icc_self)
              linarith
            · rw [hs_eq, MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
              have h1 : T + 1 - T = 1 := by ring
              rw [h1, one_mul]
    -- Bound (C * log T + B) / T^2 ≤ u k
    have hlogT : Real.log T ≤ 2 * Real.sqrt T := by
      have h1 : Real.log (Real.sqrt T) ≤ Real.sqrt T := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hT_pos)]
      have h2 : Real.log T = 2 * Real.log (Real.sqrt T) := by
        rw [Real.log_sqrt hT_pos.le]; ring
      linarith
    have hsqT1 : 1 ≤ Real.sqrt T := by rw [Real.le_sqrt (by norm_num) hT_pos.le]; linarith
    have hnum_le : C * Real.log T + B ≤ (2 * C + 1) * (1 + B) * Real.sqrt T := by
      have h1 : C * Real.log T ≤ 2 * C * Real.sqrt T := by nlinarith [hlogT, hC_pos]
      have h2 : B ≤ B * Real.sqrt T := by nlinarith [hsqT1, hB_nn]
      have h3 : 0 ≤ (2 * C * B + 1) * Real.sqrt T := by positivity
      nlinarith
    have hTm1_eq : ((N - 1 + k : ℕ) : ℝ) = T - 1 := by
      dsimp [T]
      have : (N - 1 + k : ℕ) + 1 = N + k := by omega
      have hcast : (((N - 1 + k : ℕ) + 1 : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢; linarith
    have hTm1_pos : 0 < T - 1 := by linarith
    have hdiff_lb : 1 / (2 * T * Real.sqrt T) ≤ 1 / Real.sqrt (T - 1) - 1 / Real.sqrt T := by
      have hs1 : 0 < Real.sqrt (T - 1) := Real.sqrt_pos.mpr hTm1_pos
      have hs2 : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
      have hs_le : Real.sqrt (T - 1) ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
      have hprod : (Real.sqrt T - Real.sqrt (T - 1)) * (Real.sqrt T + Real.sqrt (T - 1)) = 1 := by
        nlinarith [Real.sq_sqrt hT_pos.le, Real.sq_sqrt hTm1_pos.le]
      have hsub_ge : 1 / (2 * Real.sqrt T) ≤ Real.sqrt T - Real.sqrt (T - 1) := by
        rw [div_le_iff₀ (by positivity)]
        have : Real.sqrt T + Real.sqrt (T - 1) ≤ 2 * Real.sqrt T := by linarith
        nlinarith [hprod, sub_nonneg.mpr hs_le]
      have hsub_eq : 1 / Real.sqrt (T - 1) - 1 / Real.sqrt T =
          (Real.sqrt T - Real.sqrt (T - 1)) / (Real.sqrt (T - 1) * Real.sqrt T) := by
        field_simp [hs1.ne', hs2.ne']
      rw [hsub_eq]
      calc 1 / (2 * T * Real.sqrt T)
          = (1 / (2 * Real.sqrt T)) / T := by field_simp [hT_pos.ne', hs2.ne']
        _ ≤ (Real.sqrt T - Real.sqrt (T - 1)) / (Real.sqrt (T - 1) * Real.sqrt T) := by
            have hden_le : Real.sqrt (T - 1) * Real.sqrt T ≤ T := by
              calc Real.sqrt (T - 1) * Real.sqrt T ≤ Real.sqrt T * Real.sqrt T := by gcongr
                _ = T := Real.mul_self_sqrt hT_pos.le
            exact div_le_div₀ (sub_nonneg.mpr hs_le) hsub_ge (by positivity) hden_le
    calc ∫ t in s k, ‖h_z t‖
        ≤ (C * Real.log T + B) / T ^ 2 := hint_le
      _ ≤ ((2 * C + 1) * (1 + B) * Real.sqrt T) / T ^ 2 := by gcongr
      _ = 2 * (2 * C + 1) * (1 + B) * (1 / (2 * T * Real.sqrt T)) := by
          have hs2 : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
          have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
          field_simp [hT_pos.ne', hs2.ne']
          nlinarith [hsq]
      _ ≤ 2 * (2 * C + 1) * (1 + B) * (1 / Real.sqrt (T - 1) - 1 / Real.sqrt T) := by gcongr
      _ = u k := by dsimp [u]; rw [hTm1_eq]
  have hsum_norm : Summable (fun k : ℕ => ∫ t in s k, ‖h_z t‖) :=
    Summable.of_nonneg_of_le (fun k => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun k => (hblock k).2) hu_hasSum.summable
  have hint_all : IntegrableOn h_z (Set.Ioi (N : ℝ)) volume := by
    rw [hunion]
    exact MeasureTheory.integrableOn_iUnion_of_summable_integral_norm (fun k => (hblock k).1) hsum_norm
  refine ⟨hint_all, ?_⟩
  have hnorm_eq : ∫ t in Set.Ioi (N : ℝ), |h_z t| = ∑' k : ℕ, ∫ t in s k, ‖h_z t‖ := by
    have heq : (fun t => |h_z t|) = (fun t => ‖h_z t‖) := by ext t; exact (Real.norm_eq_abs _).symm
    rw [heq, hunion]
    exact MeasureTheory.integral_iUnion hmeas_s hdisj_s (by rw [← hunion]; exact hint_all.norm)
  rw [hnorm_eq]
  have htsum_le : ∑' k : ℕ, ∫ t in s k, ‖h_z t‖ ≤ 2 * (2 * C + 1) * (1 + B) / Real.sqrt ((N - 1 : ℕ) : ℝ) := by
    rw [← hu_hasSum.tsum_eq]
    exact hsum_norm.tsum_le_tsum (fun k => (hblock k).2) hu_hasSum.summable
  have hN_ratio : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt ((N - 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have : (N : ℝ) ≤ 4 * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N - 1))
    linarith
  have hsqNm1_pos : 0 < Real.sqrt ((N - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N - 1))
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  calc ∑' k : ℕ, ∫ t in s k, ‖h_z t‖
      ≤ 2 * (2 * C + 1) * (1 + B) / Real.sqrt ((N - 1 : ℕ) : ℝ) := htsum_le
    _ ≤ 4 * (2 * C + 1) * (1 + B) / Real.sqrt (N : ℝ) := by
        rw [div_le_div_iff₀ hsqNm1_pos hsqN_pos]
        have hpos : 0 ≤ 2 * (2 * C + 1) * (1 + B) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hN_ratio hpos]

private lemma shifted_rect_error (hRH : RiemannHypothesis)
    (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0)
    (hPoly : ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let s₀ : ℝ := 1 / 2 + ε
    let h_g : ℝ → ℝ := fun t => Real.log (‖g ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖g (s₀ : ℂ)‖) * (1 / t ^ 2)
    ∃ C_err > 0, ∀ R : ℝ, 4 ≤ R →
      IntegrableOn h_g (Set.Ioc 0 R) volume ∧
      |(∫ t in (0 : ℝ)..R, h_g t) - (Real.pi / 2 : ℝ) * (deriv g (s₀ : ℂ) / g (s₀ : ℂ)).re| ≤
        C_err * (1 + Real.log (1 + R)) / R := by
  intro s₀ h_g
  have hs₀_gt : 1 / 2 < s₀ := by dsimp [s₀]; linarith
  have hg_s₀_pos : 0 < (g (s₀ : ℂ)).re := g_real_pos hRH hneg hs₀_gt.le
  have hg_s₀_norm : ‖g (s₀ : ℂ)‖ = (g (s₀ : ℂ)).re := by
    have h1 : g (s₀ : ℂ) = ((g (s₀ : ℂ)).re : ℂ) :=
      Complex.ext (ofReal_re _).symm (by rw [g_real_im, ofReal_im])
    conv_lhs => rw [h1]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg_s₀_pos]
  obtain ⟨K_ε, hKε_pos, hlog_rect⟩ := log_g_bound_on_rect hRH hneg hPoly hε0 hε1
  let A₀ : ℝ := |Real.log (g (s₀ : ℂ)).re|
  refine ⟨4 * (K_ε + A₀ + 1), by positivity, fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  obtain ⟨L, hL_diff, hLs₀, hL_deriv, hL_exp, hL_rect0⟩ := hlog_rect R hR
  let M : ℝ := 4 * (R + 4) ^ 2 / ε + 4
  let c : ℂ := ((s₀ + M : ℝ) : ℂ)
  let Rad : ℝ := M + 3 * ε / 4
  have hL_rect : ∀ z : ℂ, s₀ ≤ z.re → z.re ≤ s₀ + R → |z.im| ≤ R →
      z ∈ ball c Rad ∧ ‖L z‖ ≤ K_ε * (1 + Real.log (1 + R)) := hL_rect0
  have hs₀_ball : (s₀ : ℂ) ∈ ball c Rad := (hL_rect (s₀ : ℂ) (by simp) (by simp; linarith) (by simp; linarith)).1
  let q₁ : ℂ → ℂ := fun z => if z = (s₀ : ℂ) then deriv L (s₀ : ℂ) else (L z - L (s₀ : ℂ)) / (z - (s₀ : ℂ))
  let Q : ℂ → ℂ := fun z => if z = (s₀ : ℂ) then deriv q₁ (s₀ : ℂ) else (q₁ z - q₁ (s₀ : ℂ)) / (z - (s₀ : ℂ))
  have hq₁_diff : DifferentiableOn ℂ q₁ (ball c Rad) :=
    differentiableOn_slope (isOpen_ball.mem_nhds hs₀_ball) hL_diff
  have hQ_diff : DifferentiableOn ℂ Q (ball c Rad) :=
    differentiableOn_slope (isOpen_ball.mem_nhds hs₀_ball) hq₁_diff
  have hQ_eq : ∀ z : ℂ, z ≠ (s₀ : ℂ) →
      Q z = (L z - L (s₀ : ℂ)) / (z - (s₀ : ℂ)) ^ 2 - deriv L (s₀ : ℂ) * (z - (s₀ : ℂ))⁻¹ := by
    intro z hz
    dsimp [Q, q₁]
    rw [if_neg hz, if_neg hz, if_pos rfl]
    have hne : z - (s₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hne]
  have hdL_s₀ : deriv L (s₀ : ℂ) = deriv g (s₀ : ℂ) / g (s₀ : ℂ) := (hL_deriv (s₀ : ℂ) hs₀_ball).deriv
  have hdL_im : (deriv L (s₀ : ℂ)).im = 0 := by
    rw [hdL_s₀]
    have hdg_im : (deriv g (s₀ : ℂ)).im = 0 := by
      have hd : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (s₀ : ℂ)) s₀ := by
        simpa [Function.comp_def, mul_one] using (g_differentiable (s₀ : ℂ)).hasDerivAt.comp_ofReal
      have hi : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) (deriv g (s₀ : ℂ)).im s₀ :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ hd
      have heq : (fun t : ℝ => (g (t : ℂ)).im) = fun _ => (0 : ℝ) := by ext t; exact g_real_im t
      rw [heq] at hi; exact hi.unique (hasDerivAt_const s₀ (0 : ℝ))
    rw [Complex.div_im, hdg_im, g_real_im s₀]; ring
  let z_bl : ℂ := (s₀ : ℂ) - (R : ℂ) * I
  let z_tr : ℂ := ((s₀ + R : ℝ) : ℂ) + (R : ℂ) * I
  have hrect_sub : Set.uIcc z_bl.re z_tr.re ×ℂ Set.uIcc z_bl.im z_tr.im ⊆ ball c Rad := by
    intro z hz
    have hre_bl : z_bl.re = s₀ := by simp [z_bl]
    have hre_tr : z_tr.re = s₀ + R := by simp [z_tr]
    have him_bl : z_bl.im = -R := by simp [z_bl]
    have him_tr : z_tr.im = R := by simp [z_tr]
    rw [Complex.mem_reProdIm, hre_bl, hre_tr, him_bl, him_tr,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hz
    exact (hL_rect z hz.1.1 hz.1.2 (abs_le.mpr hz.2)).1
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Q z_bl z_tr
    (hQ_diff.mono hrect_sub)
  have hre_bl : z_bl.re = s₀ := by simp [z_bl]
  have hre_tr : z_tr.re = s₀ + R := by simp [z_tr]
  have him_bl : z_bl.im = -R := by simp [z_bl]
  have him_tr : z_tr.im = R := by simp [z_tr]
  rw [hre_bl, hre_tr, him_bl, him_tr] at hcauchy
  have hQ_left_cont : ContinuousOn (fun y : ℝ => Q ((s₀ : ℂ) + (y : ℂ) * I)) (Set.uIcc (-R) R) := by
    refine hQ_diff.continuousOn.comp (by fun_prop) fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact (hL_rect _ (by simp) (by simp; linarith) (by simp; exact abs_le.mpr hy)).1
  have hre_pt : ∀ y : ℝ, |y| ≤ R → y ≠ 0 → (Q ((s₀ : ℂ) + (y : ℂ) * I)).re = -h_g y := by
    intro y hyR hy0
    have hne : (s₀ : ℂ) + (y : ℂ) * I ≠ (s₀ : ℂ) := by
      intro h; have := congrArg Complex.im h; simp at this; exact hy0 this
    rw [hQ_eq _ hne]
    have hsub : (s₀ : ℂ) + (y : ℂ) * I - (s₀ : ℂ) = (y : ℂ) * I := by ring
    rw [hsub]
    have hsq : ((y : ℂ) * I) ^ 2 = ((-(y ^ 2) : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    have hinv : ((y : ℂ) * I)⁻¹ = ((-(1 / y) : ℝ) : ℂ) * I := by
      have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
      push_cast; field_simp [hyc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
    rw [hsq, hinv, sub_re, div_ofReal_re]
    have hterm2 : (deriv L (s₀ : ℂ) * (((-(1 / y) : ℝ) : ℂ) * I)).re = 0 := by
      rw [mul_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, hdL_im]; ring
    have hy_mem : (s₀ : ℂ) + (y : ℂ) * I ∈ ball c Rad :=
      (hL_rect _ (by simp) (by simp; linarith) (by simp; exact hyR)).1
    have hL_y_re : (L ((s₀ : ℂ) + (y : ℂ) * I)).re = Real.log ‖g ((s₀ : ℂ) + (y : ℂ) * I)‖ := by
      have hexp := congrArg norm (hL_exp _ hy_mem)
      rw [Complex.norm_exp] at hexp
      rw [← hexp, Real.log_exp]
    have hL_s₀_re : (L (s₀ : ℂ)).re = Real.log ‖g (s₀ : ℂ)‖ := by
      rw [hLs₀, ofReal_re, hg_s₀_norm]
    have hg_y_pos : 0 < ‖g ((s₀ : ℂ) + (y : ℂ) * I)‖ :=
      norm_pos_iff.mpr (g_ne_zero_of_RH hRH hneg (by simp; linarith))
    have hg_s₀_npos : 0 < ‖g (s₀ : ℂ)‖ := by rw [hg_s₀_norm]; exact hg_s₀_pos
    rw [hterm2, sub_zero, sub_re, hL_y_re, hL_s₀_re, ← Real.log_div hg_y_pos.ne' hg_s₀_npos.ne']
    dsimp [h_g]; ring
  have h_g_int_0R : IntegrableOn h_g (Set.Ioc 0 R) volume := by
    have hQre_cont : ContinuousOn (fun y : ℝ => -(Q ((s₀ : ℂ) + (y : ℂ) * I)).re) (Set.Icc 0 R) :=
      (Complex.continuous_re.comp_continuousOn hQ_left_cont).neg.mono fun y hy => by
        rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hy.1], hy.2⟩
    have hQre_int : IntegrableOn (fun y : ℝ => -(Q ((s₀ : ℂ) + (y : ℂ) * I)).re) (Set.Ioc 0 R) volume :=
      hQre_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hQre_int.congr_fun (fun y hy => ?_) measurableSet_Ioc
    dsimp only
    have hy0 : y ≠ 0 := hy.1.ne'
    have hyR : |y| ≤ R := by rw [abs_of_pos hy.1]; exact hy.2
    rw [hre_pt y hyR hy0, neg_neg]
  refine ⟨h_g_int_0R, ?_⟩
  -- Left vertical integral imaginary part = -2 * ∫_0^R h_g
  have hleft_im : (I • ∫ y in (-R)..R, Q ((s₀ : ℂ) + (y : ℂ) * I)).im =
      -2 * ∫ t in (0 : ℝ)..R, h_g t := by
    have hre_int : (I • ∫ y in (-R)..R, Q ((s₀ : ℂ) + (y : ℂ) * I)).im =
        ∫ y in (-R)..R, (Q ((s₀ : ℂ) + (y : ℂ) * I)).re := by
      rw [smul_eq_mul, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      exact (Complex.reCLM.intervalIntegral_comp_comm hQ_left_cont.intervalIntegrable).symm
    rw [hre_int]
    have hsplit_int : ∫ y in (-R)..R, (Q ((s₀ : ℂ) + (y : ℂ) * I)).re =
        (∫ y in (-R)..(0 : ℝ), (Q ((s₀ : ℂ) + (y : ℂ) * I)).re) +
        (∫ y in (0 : ℝ)..R, (Q ((s₀ : ℂ) + (y : ℂ) * I)).re) := by
      have hc := (Complex.continuous_re.comp_continuousOn hQ_left_cont)
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (fun y hy => by rw [Set.uIcc_of_le (by linarith)] at hy ⊢; exact ⟨hy.1, by linarith [hy.2]⟩)).intervalIntegrable)
        ((hc.mono (fun y hy => by rw [Set.uIcc_of_le (by linarith)] at hy ⊢; exact ⟨by linarith [hy.1], hy.2⟩)).intervalIntegrable)).symm
    have hpos_part : ∫ y in (0 : ℝ)..R, (Q ((s₀ : ℂ) + (y : ℂ) * I)).re = -(∫ t in (0 : ℝ)..R, h_g t) := by
      rw [intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hR_pos.le,
        ← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      exact hre_pt y (by rw [abs_of_pos hy.1]; exact hy.2) hy.1.ne'
    have hneg_part : ∫ y in (-R)..(0 : ℝ), (Q ((s₀ : ℂ) + (y : ℂ) * I)).re = -(∫ t in (0 : ℝ)..R, h_g t) := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun y : ℝ => (Q ((s₀ : ℂ) + (y : ℂ) * I)).re) (a := (0 : ℝ)) (b := R)
      rw [neg_zero] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hR_pos.le,
        ← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      have hny0 : -y ≠ 0 := neg_ne_zero.mpr hy.1.ne'
      have hnyR : |-y| ≤ R := by rw [abs_neg, abs_of_pos hy.1]; exact hy.2
      rw [hre_pt (-y) hnyR hny0]
      dsimp [h_g]
      have heven : ‖g ((s₀ : ℂ) + ((-y : ℝ) : ℂ) * I)‖ = ‖g ((s₀ : ℂ) + (y : ℂ) * I)‖ := by
        simpa [sub_eq_add_neg, neg_mul] using g_norm_even s₀ y
      rw [heven, neg_sq]
    rw [hsplit_int, hneg_part, hpos_part]; ring
  -- Rewrite the 3 outer integrals in terms of (L - L(s₀))/(z - s₀)^2 minus L'(s₀)/(z - s₀)
  let B_err : ℂ := ∫ x in (0 : ℝ)..R, (L ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) - (R : ℂ) * I) ^ 2
  let T_err : ℂ := ∫ x in (0 : ℝ)..R, (L ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) + (R : ℂ) * I) ^ 2
  let R_err : ℂ := ∫ y in (-R)..R, (L ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I) - L (s₀ : ℂ)) / ((R : ℂ) + (y : ℂ) * I) ^ 2
  have hbot_eq : ∫ x in s₀..(s₀ + R), Q ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      B_err - deriv L (s₀ : ℂ) * ∫ x in (0 : ℝ)..R, ((x : ℂ) - (R : ℂ) * I)⁻¹ := by
    have hshift := intervalIntegral.integral_comp_add_left
      (fun x : ℝ => Q ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) s₀ (a := 0) (b := R)
    rw [add_zero] at hshift; rw [← hshift]
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) R,
        Q (((s₀ + x : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I) =
          (L ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) - (R : ℂ) * I) ^ 2 -
          deriv L (s₀ : ℂ) * ((x : ℂ) - (R : ℂ) * I)⁻¹ := by
      intro x _
      have hne : ((s₀ + x : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I ≠ (s₀ : ℂ) := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      rw [hQ_eq _ hne]
      have h1 : ((s₀ + x : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I = (s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I := by push_cast; ring
      have h2 : (s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I - (s₀ : ℂ) = (x : ℂ) - (R : ℂ) * I := by ring
      rw [h1, h2]
    rw [intervalIntegral.integral_congr hpt]
    have hc1 : ContinuousOn (fun x : ℝ => (L ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) - (R : ℂ) * I) ^ 2) (Set.uIcc 0 R) := by
      refine ContinuousOn.div ?_ (by fun_prop) fun x _ h => ?_
      · refine (hL_diff.continuousOn.comp (by fun_prop) fun x hx => ?_).sub continuousOn_const
        rw [Set.uIcc_of_le hR_pos.le] at hx
        exact (hL_rect _ (by simp; linarith only [hx.1]) (by simp; linarith only [hx.2]) (by simp; rw [abs_of_pos hR_pos])).1
      · have h0 := eq_zero_of_pow_eq_zero h; have := congrArg Complex.im h0; simp at this; linarith
    have hc2 : ContinuousOn (fun x : ℝ => deriv L (s₀ : ℂ) * ((x : ℂ) - (R : ℂ) * I)⁻¹) (Set.uIcc 0 R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ h => by
        have := congrArg Complex.im h; simp at this; linarith)
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have htop_eq : ∫ x in s₀..(s₀ + R), Q ((x : ℂ) + (R : ℂ) * I) =
      T_err - deriv L (s₀ : ℂ) * ∫ x in (0 : ℝ)..R, ((x : ℂ) + (R : ℂ) * I)⁻¹ := by
    have hshift := intervalIntegral.integral_comp_add_left
      (fun x : ℝ => Q ((x : ℂ) + (R : ℂ) * I)) s₀ (a := 0) (b := R)
    rw [add_zero] at hshift; rw [← hshift]
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) R,
        Q (((s₀ + x : ℝ) : ℂ) + (R : ℂ) * I) =
          (L ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) + (R : ℂ) * I) ^ 2 -
          deriv L (s₀ : ℂ) * ((x : ℂ) + (R : ℂ) * I)⁻¹ := by
      intro x _
      have hne : ((s₀ + x : ℝ) : ℂ) + (R : ℂ) * I ≠ (s₀ : ℂ) := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      rw [hQ_eq _ hne]
      have h1 : ((s₀ + x : ℝ) : ℂ) + (R : ℂ) * I = (s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I := by push_cast; ring
      have h2 : (s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I - (s₀ : ℂ) = (x : ℂ) + (R : ℂ) * I := by ring
      rw [h1, h2]
    rw [intervalIntegral.integral_congr hpt]
    have hc1 : ContinuousOn (fun x : ℝ => (L ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) + (R : ℂ) * I) ^ 2) (Set.uIcc 0 R) := by
      refine ContinuousOn.div ?_ (by fun_prop) fun x _ h => ?_
      · refine (hL_diff.continuousOn.comp (by fun_prop) fun x hx => ?_).sub continuousOn_const
        rw [Set.uIcc_of_le hR_pos.le] at hx
        exact (hL_rect _ (by simp; linarith only [hx.1]) (by simp; linarith only [hx.2]) (by simp; rw [abs_of_pos hR_pos])).1
      · have h0 := eq_zero_of_pow_eq_zero h; have := congrArg Complex.im h0; simp at this; linarith
    have hc2 : ContinuousOn (fun x : ℝ => deriv L (s₀ : ℂ) * ((x : ℂ) + (R : ℂ) * I)⁻¹) (Set.uIcc 0 R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ h => by
        have := congrArg Complex.im h; simp at this; linarith)
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have hright_eq : ∫ y in (-R)..R, Q (((s₀ + R : ℝ) : ℂ) + (y : ℂ) * I) =
      R_err - deriv L (s₀ : ℂ) * ∫ y in (-R)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹ := by
    have hpt : ∀ y ∈ Set.uIcc (-R) R,
        Q (((s₀ + R : ℝ) : ℂ) + (y : ℂ) * I) =
          (L ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I) - L (s₀ : ℂ)) / ((R : ℂ) + (y : ℂ) * I) ^ 2 -
          deriv L (s₀ : ℂ) * ((R : ℂ) + (y : ℂ) * I)⁻¹ := by
      intro y _
      have hne : ((s₀ + R : ℝ) : ℂ) + (y : ℂ) * I ≠ (s₀ : ℂ) := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [hQ_eq _ hne]
      have h1 : ((s₀ + R : ℝ) : ℂ) + (y : ℂ) * I = (s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I := by push_cast; ring
      have h2 : (s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I - (s₀ : ℂ) = (R : ℂ) + (y : ℂ) * I := by ring
      rw [h1, h2]
    rw [intervalIntegral.integral_congr hpt]
    have hc1 : ContinuousOn (fun y : ℝ => (L ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I) - L (s₀ : ℂ)) / ((R : ℂ) + (y : ℂ) * I) ^ 2) (Set.uIcc (-R) R) := by
      refine ContinuousOn.div ?_ (by fun_prop) fun y _ h => ?_
      · refine (hL_diff.continuousOn.comp (by fun_prop) fun y hy => ?_).sub continuousOn_const
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact (hL_rect _ (by simp; linarith only [hR_pos]) (by simp) (by simp; exact abs_le.mpr hy)).1
      · have h0 := eq_zero_of_pow_eq_zero h; have := congrArg Complex.re h0; simp at this; linarith
    have hc2 : ContinuousOn (fun y : ℝ => deriv L (s₀ : ℂ) * ((R : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-R) R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ h => by
        have := congrArg Complex.re h; simp at this; linarith)
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  -- Combine Cauchy equation with outer_rect_inv_integral and hleft_im
  have hcombine : B_err - T_err + I • R_err - deriv L (s₀ : ℂ) * ((Real.pi : ℂ) * I) -
      I • ∫ y in (-R)..R, Q ((s₀ : ℂ) + (y : ℂ) * I) = 0 := by
    rw [← outer_rect_inv_integral hR_pos]
    rw [hbot_eq, htop_eq, hright_eq] at hcauchy
    linear_combination hcauchy
  have hdiff_eq : (∫ t in (0 : ℝ)..R, h_g t) - (Real.pi / 2 : ℝ) * (deriv g (s₀ : ℂ) / g (s₀ : ℂ)).re =
      -(1 / 2 : ℝ) * (B_err - T_err + I • R_err).im := by
    have him := congrArg Complex.im hcombine
    simp only [sub_im, add_im, zero_im, hleft_im] at him
    have hmul_im : (deriv L (s₀ : ℂ) * ((Real.pi : ℂ) * I)).im = (deriv g (s₀ : ℂ) / g (s₀ : ℂ)).re * Real.pi := by
      rw [mul_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, hdL_s₀]; ring
    rw [hmul_im] at him
    simp only [sub_im, add_im]
    linarith only [him]
  -- Bound B_err, T_err, R_err
  have hlogR_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith only [hR])
  let M_L : ℝ := (K_ε + A₀) * (1 + Real.log (1 + R))
  have hML_nn : 0 ≤ M_L := by dsimp [M_L, A₀]; positivity
  have hA₀_nn : 0 ≤ A₀ := abs_nonneg _
  have hL_s₀_norm : ‖L (s₀ : ℂ)‖ = A₀ := by
    rw [hLs₀, Complex.norm_real, Real.norm_eq_abs]
  have hB_le : ‖B_err‖ ≤ M_L / R := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => (L ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) - (R : ℂ) * I) ^ 2)
      (a := (0 : ℝ)) (b := R) (C := M_L / R ^ 2) fun x hx => by
        rw [Set.uIoc_of_le hR_pos.le] at hx
        have hLz := (hL_rect ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I)
          (by simp; linarith only [hx.1]) (by simp; linarith only [hx.2]) (by simp; rw [abs_of_pos hR_pos])).2
        have hnum : ‖L ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I) - L (s₀ : ℂ)‖ ≤ M_L := by
          calc ‖L ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I) - L (s₀ : ℂ)‖
              ≤ ‖L ((s₀ : ℂ) + (x : ℂ) - (R : ℂ) * I)‖ + ‖L (s₀ : ℂ)‖ := norm_sub_le _ _
            _ ≤ K_ε * (1 + Real.log (1 + R)) + A₀ := by rw [hL_s₀_norm]; linarith only [hLz]
            _ ≤ (K_ε + A₀) * (1 + Real.log (1 + R)) := by nlinarith only [hlogR_nn, hA₀_nn]
        have hden : R ^ 2 ≤ ‖((x : ℂ) - (R : ℂ) * I) ^ 2‖ := by
          rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith only
        rw [norm_div]
        exact div_le_div₀ hML_nn hnum (by positivity) hden
    calc ‖B_err‖ ≤ (M_L / R ^ 2) * |R - 0| := h1
      _ = M_L / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  have hT_le : ‖T_err‖ ≤ M_L / R := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => (L ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I) - L (s₀ : ℂ)) / ((x : ℂ) + (R : ℂ) * I) ^ 2)
      (a := (0 : ℝ)) (b := R) (C := M_L / R ^ 2) fun x hx => by
        rw [Set.uIoc_of_le hR_pos.le] at hx
        have hLz := (hL_rect ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I)
          (by simp; linarith only [hx.1]) (by simp; linarith only [hx.2]) (by simp; rw [abs_of_pos hR_pos])).2
        have hnum : ‖L ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I) - L (s₀ : ℂ)‖ ≤ M_L := by
          calc ‖L ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I) - L (s₀ : ℂ)‖
              ≤ ‖L ((s₀ : ℂ) + (x : ℂ) + (R : ℂ) * I)‖ + ‖L (s₀ : ℂ)‖ := norm_sub_le _ _
            _ ≤ K_ε * (1 + Real.log (1 + R)) + A₀ := by rw [hL_s₀_norm]; linarith only [hLz]
            _ ≤ (K_ε + A₀) * (1 + Real.log (1 + R)) := by nlinarith only [hlogR_nn, hA₀_nn]
        have hden : R ^ 2 ≤ ‖((x : ℂ) + (R : ℂ) * I) ^ 2‖ := by
          rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith only
        rw [norm_div]
        exact div_le_div₀ hML_nn hnum (by positivity) hden
    calc ‖T_err‖ ≤ (M_L / R ^ 2) * |R - 0| := h1
      _ = M_L / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  have hR_le : ‖R_err‖ ≤ 2 * M_L / R := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => (L ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I) - L (s₀ : ℂ)) / ((R : ℂ) + (y : ℂ) * I) ^ 2)
      (a := -R) (b := R) (C := M_L / R ^ 2) fun y hy => by
        rw [Set.uIoc_of_le (by linarith only [hR_pos])] at hy
        have hLz := (hL_rect ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I)
          (by simp; linarith only [hR_pos]) (by simp) (by simp; exact abs_le.mpr ⟨hy.1.le, hy.2⟩)).2
        have hnum : ‖L ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I) - L (s₀ : ℂ)‖ ≤ M_L := by
          calc ‖L ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I) - L (s₀ : ℂ)‖
              ≤ ‖L ((s₀ : ℂ) + (R : ℂ) + (y : ℂ) * I)‖ + ‖L (s₀ : ℂ)‖ := norm_sub_le _ _
            _ ≤ K_ε * (1 + Real.log (1 + R)) + A₀ := by rw [hL_s₀_norm]; linarith only [hLz]
            _ ≤ (K_ε + A₀) * (1 + Real.log (1 + R)) := by nlinarith only [hlogR_nn, hA₀_nn]
        have hden : R ^ 2 ≤ ‖((R : ℂ) + (y : ℂ) * I) ^ 2‖ := by
          rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith only
        rw [norm_div]
        exact div_le_div₀ hML_nn hnum (by positivity) hden
    calc ‖R_err‖ ≤ (M_L / R ^ 2) * |R - (-R)| := h1
      _ = 2 * M_L / R := by
          have : R - (-R) = 2 * R := by ring
          rw [this, abs_of_pos (by linarith only [hR_pos] : 0 < 2 * R)]
          field_simp [hR_pos.ne']
  rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_norm : |(B_err - T_err + I • R_err).im| ≤ 4 * M_L / R := by
    calc |(B_err - T_err + I • R_err).im|
        ≤ ‖B_err - T_err + I • R_err‖ := Complex.abs_im_le_norm _
      _ ≤ ‖B_err - T_err‖ + ‖I • R_err‖ := norm_add_le _ _
      _ ≤ (‖B_err‖ + ‖T_err‖) + ‖R_err‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
          linarith only [norm_sub_le B_err T_err]
      _ ≤ 4 * M_L / R := by
          have h4 : M_L / R + M_L / R + 2 * M_L / R = 4 * M_L / R := by ring
          linarith only [hB_le, hT_le, hR_le, h4]
  calc (1 / 2 : ℝ) * |(B_err - T_err + I • R_err).im|
      ≤ (1 / 2 : ℝ) * (4 * M_L / R) := by gcongr
    _ = 2 * (K_ε + A₀) * (1 + Real.log (1 + R)) / R := by dsimp [M_L]; ring
    _ ≤ 4 * (K_ε + A₀ + 1) * (1 + Real.log (1 + R)) / R := by
        have h24 : 2 * (K_ε + A₀) ≤ 4 * (K_ε + A₀ + 1) := by linarith only [hKε_pos, hA₀_nn]
        gcongr

private lemma shifted_integral_eq (hRH : RiemannHypothesis)
    (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0)
    (hPoly : ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2)
    (hL1 : ∃ C > 0, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ T : ℝ, 4 ≤ T →
      IntegrableOn (fun t : ℝ => |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖|)
        (Set.Icc T (T + 1)) volume ∧
      ∫ t in Set.Icc T (T + 1), |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤ C * Real.log T)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let s₀ : ℝ := 1 / 2 + ε
    IntegrableOn (fun t : ℝ =>
        Real.log (‖riemannZeta ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (s₀ : ℂ)‖) * (1 / t ^ 2))
      (Set.Ioi 0) volume ∧
    -(1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
        Real.log (‖riemannZeta ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (s₀ : ℂ)‖) * (1 / t ^ 2) =
      1 / (1 - s₀) - (1 / 2 : ℝ) * (deriv riemannZeta (s₀ : ℂ) / riemannZeta (s₀ : ℂ)).re := by
  intro s₀
  have hs₀_gt : 1 / 2 < s₀ := by dsimp [s₀]; linarith
  have hs₀_lt1 : s₀ < 1 := by dsimp [s₀]; linarith
  have ha_pos : 0 < 1 - s₀ := by linarith
  have hs₀_ne1 : (s₀ : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hz_s₀_ne : riemannZeta (s₀ : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_RH_gt_half hRH (by simpa using hs₀_gt) hs₀_ne1
  let h_g : ℝ → ℝ := fun t => Real.log (‖g ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖g (s₀ : ℂ)‖) * (1 / t ^ 2)
  let h_z : ℝ → ℝ := fun t =>
    Real.log (‖riemannZeta ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (s₀ : ℂ)‖) * (1 / t ^ 2)
  let h_lin : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (1 + t ^ 2 / (1 - s₀) ^ 2) * (1 / t ^ 2)
  have hsplit_pt : ∀ t : ℝ, 0 < t → h_g t = h_lin t + h_z t := by
    intro t ht
    have hst_ne1 : (s₀ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hz_st_ne : riemannZeta ((s₀ : ℂ) + (t : ℂ) * I) ≠ 0 :=
      riemannZeta_ne_zero_of_RH_gt_half hRH (by simp; linarith) hst_ne1
    have hrat : ‖g ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖g (s₀ : ℂ)‖ =
        (‖1 - ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖1 - (s₀ : ℂ)‖) *
          (‖riemannZeta ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (s₀ : ℂ)‖) := by
      dsimp [g]; rw [if_neg hst_ne1, if_neg hs₀_ne1]
      simp only [norm_div, norm_mul, Complex.norm_ofNat]
      have hz_half : ‖riemannZeta (1 / 2 : ℂ)‖ ≠ 0 :=
        (norm_pos_iff.mpr (riemannZeta_half_ne_zero hneg)).ne'
      field_simp [hz_half]
    have hlin_norm : ‖1 - ((s₀ : ℂ) + (t : ℂ) * I)‖ / ‖1 - (s₀ : ℂ)‖ =
        Real.sqrt (1 + t ^ 2 / (1 - s₀) ^ 2) := by
      have h1 : ‖1 - (s₀ : ℂ)‖ = 1 - s₀ := by
        have : 1 - (s₀ : ℂ) = ((1 - s₀ : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
      have h2 : ‖1 - ((s₀ : ℂ) + (t : ℂ) * I)‖ ^ 2 = (1 - s₀) ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [h1, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, h2]
      field_simp [ha_pos.ne']
    dsimp [h_g, h_lin, h_z]
    rw [hrat, hlin_norm, Real.log_mul (by positivity) (div_pos (norm_pos_iff.mpr hz_st_ne) (norm_pos_iff.mpr hz_s₀_ne)).ne',
      Real.log_sqrt (by positivity)]
    ring
  obtain ⟨C_err, hC_err_pos, hrect⟩ := shifted_rect_error hRH hneg hPoly hε0 hε1
  obtain ⟨hlin_int, hlin_val⟩ := log_one_add_sq_div_sq_integral ha_pos
  obtain ⟨_, _, htail⟩ := zeta_tail_integrable_and_bound hL1
  have hz_int_Ioi4 : IntegrableOn h_z (Set.Ioi (4 : ℝ)) volume :=
    (htail s₀ hs₀_gt.le hs₀_lt1.le 4 le_rfl).1
  have hz_int_Ioc4 : IntegrableOn h_z (Set.Ioc 0 4) volume := by
    have hg4 : IntegrableOn h_g (Set.Ioc 0 4) volume := (hrect 4 le_rfl).1
    have hlin4 : IntegrableOn h_lin (Set.Ioc 0 4) volume := hlin_int.mono_set Set.Ioc_subset_Ioi_self
    refine (hg4.sub hlin4).congr_fun (fun t ht => ?_) measurableSet_Ioc
    change h_g t - h_lin t = h_z t
    linarith [hsplit_pt t ht.1]
  have hz_int_Ioi : IntegrableOn h_z (Set.Ioi 0) volume := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 4 ∪ Set.Ioi 4 := (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion]
    exact hz_int_Ioc4.union hz_int_Ioi4
  have hg_int_Ioi : IntegrableOn h_g (Set.Ioi 0) volume :=
    (hlin_int.add hz_int_Ioi).congr_fun (fun t ht => (hsplit_pt t ht).symm) measurableSet_Ioi
  -- Limit ∫_0^R h_g → (pi/2) * (g'(s₀)/g(s₀)).re
  have hrect_lim : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, h_g t) atTop
      (𝓝 ((Real.pi / 2 : ℝ) * (deriv g (s₀ : ℂ) / g (s₀ : ℂ)).re)) := by
    have htend0 : Tendsto (fun R : ℝ => C_err * (1 + Real.log (1 + R)) / R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := 5 * C_err) |>.div_atTop tendsto_sqrt_atTop)
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      have hlog : Real.log (1 + R) ≤ 4 * Real.sqrt R := by
        have h1 : Real.log (Real.sqrt (1 + R)) ≤ Real.sqrt (1 + R) := by
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 + R))]
        have h2 : Real.log (1 + R) = 2 * Real.log (Real.sqrt (1 + R)) := by
          rw [Real.log_sqrt (by linarith)]; ring
        have h3 : Real.sqrt (1 + R) ≤ 2 * Real.sqrt R := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]; linarith
        linarith
      have hsqR : 1 ≤ Real.sqrt R := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have hnum : 1 + Real.log (1 + R) ≤ 5 * Real.sqrt R := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hC_err_pos.le (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + R)])) (by linarith))]
      calc C_err * (1 + Real.log (1 + R)) / R
          ≤ C_err * (5 * Real.sqrt R) / R := by gcongr
        _ = 5 * C_err / Real.sqrt R := by
            have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
            field_simp [(by linarith : (0 : ℝ) < R).ne', (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < R)).ne']
            nlinarith [hsq]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ htend0
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact (hrect R hR).2
  have hg_val : ∫ t in Set.Ioi (0 : ℝ), h_g t = (Real.pi / 2 : ℝ) * (deriv g (s₀ : ℂ) / g (s₀ : ℂ)).re :=
    tendsto_nhds_unique (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hg_int_Ioi tendsto_id) hrect_lim
  have hg_split : ∫ t in Set.Ioi (0 : ℝ), h_g t =
      (∫ t in Set.Ioi (0 : ℝ), h_lin t) + ∫ t in Set.Ioi (0 : ℝ), h_z t := by
    rw [← MeasureTheory.integral_add hlin_int hz_int_Ioi]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => hsplit_pt t ht
  -- Compute deriv g (s₀) / g (s₀) = -1 / (1 - s₀) + deriv ζ (s₀) / ζ (s₀)
  have hlogderiv_g : (deriv g (s₀ : ℂ) / g (s₀ : ℂ)).re =
      -1 / (1 - s₀) + (deriv riemannZeta (s₀ : ℂ) / riemannZeta (s₀ : ℂ)).re := by
    have hev : g =ᶠ[𝓝 (s₀ : ℂ)] fun z => 2 * (1 - z) * riemannZeta z / riemannZeta (1 / 2 : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hs₀_ne1] with z hz
      dsimp [g]; rw [if_neg hz]
    have hdg : HasDerivAt g
        ((2 * (-1) * riemannZeta (s₀ : ℂ) + 2 * (1 - (s₀ : ℂ)) * deriv riemannZeta (s₀ : ℂ)) /
          riemannZeta (1 / 2 : ℂ)) (s₀ : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => 2 * (1 - z)) (2 * (-1)) (s₀ : ℂ) :=
        ((hasDerivAt_const (s₀ : ℂ) (1 : ℂ)).sub (hasDerivAt_id (s₀ : ℂ))).const_mul 2 |> fun h => by
          simpa using h
      have h2 : HasDerivAt riemannZeta (deriv riemannZeta (s₀ : ℂ)) (s₀ : ℂ) :=
        (differentiableAt_riemannZeta hs₀_ne1).hasDerivAt
      have h3 := (h1.mul h2).div_const (riemannZeta (1 / 2 : ℂ))
      exact h3.congr_of_eventuallyEq hev
    have hg_eq : g (s₀ : ℂ) = 2 * (1 - (s₀ : ℂ)) * riemannZeta (s₀ : ℂ) / riemannZeta (1 / 2 : ℂ) := by
      dsimp [g]; rw [if_neg hs₀_ne1]
    have hdiv_eq : deriv g (s₀ : ℂ) / g (s₀ : ℂ) =
        -1 / (1 - (s₀ : ℂ)) + deriv riemannZeta (s₀ : ℂ) / riemannZeta (s₀ : ℂ) := by
      rw [hdg.deriv, hg_eq]
      have h1s : (1 : ℂ) - (s₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hs₀_ne1.symm
      have hzh : riemannZeta (1 / 2 : ℂ) ≠ 0 := riemannZeta_half_ne_zero hneg
      field_simp [h1s, hz_s₀_ne, hzh]
    rw [hdiv_eq, add_re]
    have h1 : (-1 / (1 - (s₀ : ℂ))).re = -1 / (1 - s₀) := by
      have : -1 / (1 - (s₀ : ℂ)) = ((-1 / (1 - s₀) : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]
    rw [h1]
  refine ⟨hz_int_Ioi, ?_⟩
  have hz_val : ∫ t in Set.Ioi (0 : ℝ), h_z t =
      (Real.pi / 2 : ℝ) * (-1 / (1 - s₀) + (deriv riemannZeta (s₀ : ℂ) / riemannZeta (s₀ : ℂ)).re) -
        Real.pi / (2 * (1 - s₀)) := by
    rw [hg_split, hlin_val, hlogderiv_g] at hg_val
    linarith only [hg_val]
  rw [hz_val]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, ha_pos.ne']
  ring

/-! ### Section 5: Uniform domination and passage to the critical line `ε → 0⁺` -/

private lemma local_origin_dominated (hneg : (riemannZeta (1 / 2 : ℂ)).re < 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 / 2 + δ →
        (riemannZeta (σ : ℂ)).re < 0 ∧
        (∀ t : ℝ, |t| ≤ δ → riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0)) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 / 2 + δ → ∀ t : ℝ, t ∈ Set.Ioc 0 δ →
        |Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (σ : ℂ)‖) * (1 / t ^ 2)| ≤ M₀) := by
  have hcont_re : ContinuousAt (fun z : ℂ => (-riemannZeta z).re) (1 / 2 : ℂ) := by
    have hne : (1 / 2 : ℂ) ≠ 1 := by norm_num
    exact Complex.continuous_re.continuousAt.comp ((differentiableAt_riemannZeta hne).continuousAt.neg)
  have hpos_half : 0 < (-riemannZeta (1 / 2 : ℂ)).re := by rw [neg_re]; linarith
  have hev : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), 0 < (-riemannZeta z).re :=
    hcont_re.eventually (Ioi_mem_nhds hpos_half)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
  let r : ℝ := min (r₀ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ 1 / 8 := by dsimp [δ, r]; linarith [min_le_right (r₀ / 2) (1 / 4 : ℝ)]
  have h2r_lt : 2 * r ≤ r₀ := by dsimp [r]; linarith [min_le_left (r₀ / 2) (1 / 4 : ℝ)]
  have h2r_half : 2 * r ≤ 1 / 2 := by dsimp [r]; linarith [min_le_right (r₀ / 2) (1 / 4 : ℝ)]
  have hball_prop : ∀ z ∈ ball (1 / 2 : ℂ) (2 * r), z ≠ 1 ∧ 0 < (-riemannZeta z).re := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hne1 : z ≠ 1 := by
      intro h; subst h
      have : ‖(1 : ℂ) - 1 / 2‖ = 1 / 2 := by
        have : (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    refine ⟨hne1, hr₀ (by rw [dist_eq_norm]; linarith)⟩
  let f : ℂ → ℂ := fun z => Complex.log (-riemannZeta z)
  have hf_diff : DifferentiableOn ℂ f (ball (1 / 2 : ℂ) (2 * r)) := by
    intro z hz
    obtain ⟨hne1, hre_pos⟩ := hball_prop z hz
    have hd : HasDerivAt f (-deriv riemannZeta z / (-riemannZeta z)) z :=
      (differentiableAt_riemannZeta hne1).hasDerivAt.neg.clog (Or.inl hre_pos)
    exact hd.differentiableAt.differentiableWithinAt
  have hf1_diff : DifferentiableOn ℂ (deriv f) (ball (1 / 2 : ℂ) (2 * r)) :=
    hf_diff.deriv isOpen_ball
  have hf2_diff : DifferentiableOn ℂ (deriv (deriv f)) (ball (1 / 2 : ℂ) (2 * r)) :=
    hf1_diff.deriv isOpen_ball
  have hcl_sub : closedBall (1 / 2 : ℂ) r ⊆ ball (1 / 2 : ℂ) (2 * r) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (1 / 2 : ℂ) r).exists_bound_of_continuousOn
    (hf2_diff.continuousOn.mono hcl_sub)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ z ∈ closedBall (1 / 2 : ℂ) r, ‖deriv (deriv f) z‖ ≤ M := fun z hz =>
    (hM₀ z hz).trans (le_max_left _ _)
  have hpt_in_cl : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 / 2 + δ → ∀ u : ℝ, |u| ≤ δ →
      (σ : ℂ) + (u : ℂ) * I ∈ closedBall (1 / 2 : ℂ) r := by
    intro σ hσ0 hσ1 u hu
    rw [mem_closedBall, dist_eq_norm]
    have hsub : (σ : ℂ) + (u : ℂ) * I - (1 / 2 : ℂ) = (((σ - 1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) := by
      push_cast; ring
    rw [hsub]
    calc ‖((σ - 1 / 2 : ℝ) : ℂ) + (u : ℂ) * I‖
        ≤ ‖((σ - 1 / 2 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖ := norm_add_le _ _
      _ = |σ - 1 / 2| + |u| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ δ + δ := by rw [abs_of_nonneg (by linarith)]; linarith
      _ = r := by dsimp [δ]; ring
  refine ⟨δ, hδ_pos, hδ_le, M, hM_nn, ?_, ?_⟩
  · intro σ hσ0 hσ1
    have hσ_cl : (σ : ℂ) ∈ closedBall (1 / 2 : ℂ) r := by
      simpa using hpt_in_cl σ hσ0 hσ1 0 (by simp; linarith)
    have hre_neg : (riemannZeta (σ : ℂ)).re < 0 := by
      have hpos := (hball_prop (σ : ℂ) (hcl_sub hσ_cl)).2
      simp at hpos; linarith
    refine ⟨hre_neg, fun t ht => ?_⟩
    have hz_pos := (hball_prop _ (hcl_sub (hpt_in_cl σ hσ0 hσ1 t ht))).2
    intro h0; rw [h0] at hz_pos; simp at hz_pos
  · intro σ hσ0 hσ1 t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ δ := ht.2
    let φ : ℝ → ℝ := fun u => (f ((σ : ℂ) + (u : ℂ) * I)).re
    let ψ : ℝ → ℝ := fun u => -(deriv f ((σ : ℂ) + (u : ℂ) * I)).im
    have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt φ (ψ u) (Set.Icc 0 t) u := by
      intro u hu
      have hu_ball : (σ : ℂ) + (u : ℂ) * I ∈ ball (1 / 2 : ℂ) (2 * r) :=
        hcl_sub (hpt_in_cl σ hσ0 hσ1 u (by rw [abs_of_nonneg hu.1]; linarith [hu.2]))
      have hline : HasDerivAt (fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) I u := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I).const_add (σ : ℂ)
        simpa [one_mul] using h1
      have hcomp : HasDerivAt (fun x : ℝ => f ((σ : ℂ) + (x : ℂ) * I))
          (deriv f ((σ : ℂ) + (u : ℂ) * I) * I) u := by
        simpa [Function.comp_def] using
          (hf_diff.differentiableAt (isOpen_ball.mem_nhds hu_ball)).hasDerivAt.comp u hline
      have hre : HasDerivAt φ (deriv f ((σ : ℂ) + (u : ℂ) * I) * I).re u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
      have hval : (deriv f ((σ : ℂ) + (u : ℂ) * I) * I).re = ψ u := by
        dsimp [ψ]; rw [mul_re, I_re, I_im]; ring
      rw [hval] at hre
      exact hre.hasDerivWithinAt
    have hψ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt ψ (-(deriv (deriv f) ((σ : ℂ) + (u : ℂ) * I)).re) (Set.Icc 0 t) u := by
      intro u hu
      have hu_ball : (σ : ℂ) + (u : ℂ) * I ∈ ball (1 / 2 : ℂ) (2 * r) :=
        hcl_sub (hpt_in_cl σ hσ0 hσ1 u (by rw [abs_of_nonneg hu.1]; linarith [hu.2]))
      have hline : HasDerivAt (fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) I u := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I).const_add (σ : ℂ)
        simpa [one_mul] using h1
      have hcomp : HasDerivAt (fun x : ℝ => deriv f ((σ : ℂ) + (x : ℂ) * I))
          (deriv (deriv f) ((σ : ℂ) + (u : ℂ) * I) * I) u := by
        simpa [Function.comp_def] using
          (hf1_diff.differentiableAt (isOpen_ball.mem_nhds hu_ball)).hasDerivAt.comp u hline
      have him : HasDerivAt ψ (-(deriv (deriv f) ((σ : ℂ) + (u : ℂ) * I) * I).im) u :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hcomp).neg
      have hval : -(deriv (deriv f) ((σ : ℂ) + (u : ℂ) * I) * I).im =
          -(deriv (deriv f) ((σ : ℂ) + (u : ℂ) * I)).re := by
        rw [mul_im, I_re, I_im]; ring
      rw [hval] at him
      exact him.hasDerivWithinAt
    have hψ0 : ψ 0 = 0 := by
      dsimp [ψ]
      simp only [zero_mul, add_zero]
      have hσ_ball : (σ : ℂ) ∈ ball (1 / 2 : ℂ) (2 * r) :=
        hcl_sub (by simpa using hpt_in_cl σ hσ0 hσ1 0 (by simp; linarith))
      obtain ⟨hσ_ne1, hσ_re_pos⟩ := hball_prop (σ : ℂ) hσ_ball
      have hσ_ne1_r : σ ≠ 1 := fun h => hσ_ne1 (by exact_mod_cast h)
      have hdf : HasDerivAt f (-deriv riemannZeta (σ : ℂ) / (-riemannZeta (σ : ℂ))) (σ : ℂ) :=
        (differentiableAt_riemannZeta hσ_ne1).hasDerivAt.neg.clog (Or.inl hσ_re_pos)
      rw [hdf.deriv, neg_div_neg_eq, Complex.div_im, deriv_riemannZeta_real_im hσ_ne1_r,
        riemannZeta_real_im σ]
      ring
    have hψ_bd : ∀ u ∈ Set.Icc (0 : ℝ) t, ‖ψ u‖ ≤ M * t := by
      intro u hu
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv
        (fun x hx => by
          have hx_cl := hpt_in_cl σ hσ0 hσ1 x (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
          rw [Real.norm_eq_abs, abs_neg]
          exact (Complex.abs_re_le_norm _).trans (hM_bd _ hx_cl))
        (convex_Icc 0 t) ⟨le_rfl, ht_pos.le⟩ hu
      rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1] at hmvt
      rw [Real.norm_eq_abs]
      exact hmvt.trans (mul_le_mul_of_nonneg_left hu.2 hM_nn)
    have hφ_bd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hψ_bd
      (convex_Icc 0 t) ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos] at hφ_bd
    have hφt : φ t = Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
      dsimp [φ, f]; rw [Complex.log_re, norm_neg]
    have hφ0 : φ 0 = Real.log ‖riemannZeta (σ : ℂ)‖ := by
      dsimp [φ, f]; simp [Complex.log_re, norm_neg]
    have hzt_pos : 0 < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
      have hz_pos := (hball_prop _ (hcl_sub (hpt_in_cl σ hσ0 hσ1 t (by rw [abs_of_pos ht_pos]; exact ht_le)))).2
      exact norm_pos_iff.mpr fun h0 => by rw [h0] at hz_pos; simp at hz_pos
    have hzσ_pos : 0 < ‖riemannZeta (σ : ℂ)‖ := by
      have hz_pos := (hball_prop (σ : ℂ) (hcl_sub (by simpa using hpt_in_cl σ hσ0 hσ1 0 (by simp; linarith)))).2
      exact norm_pos_iff.mpr fun h0 => by rw [h0] at hz_pos; simp at hz_pos
    rw [hφt, hφ0, ← Real.log_div hzt_pos.ne' hzσ_pos.ne'] at hφ_bd
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / t ^ 2)]
    calc |Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (σ : ℂ)‖)| * (1 / t ^ 2)
        ≤ (M * t * t) * (1 / t ^ 2) := by gcongr
      _ = M := by field_simp [ht_pos.ne']

private lemma integrableOn_inv_sqrt_abs_sub (a b c : ℝ) :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt |t - c|) (Set.Ioc a b) volume := by
  let R : ℝ := max (|a - c|) (|b - c|) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hpos : IntegrableOn (fun t : ℝ => 1 / Real.sqrt |t - c|) (Set.Ioc c (c + R)) volume := by
    have ha_tend : Tendsto (fun n : ℕ => c + R / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 c) := by
      have h0 : Tendsto (fun n : ℕ => R / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa [add_zero] using tendsto_const_nhds.add h0
    refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := 2 * Real.sqrt R)
      (l := atTop) (a := fun n : ℕ => c + R / ((n + 2 : ℕ) : ℝ)) (b := fun _ : ℕ => c + R)
      (fun n => ?_) ha_tend tendsto_const_nhds ?_
    · have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt |t - c|)
          (Set.Icc (c + R / ((n + 2 : ℕ) : ℝ)) (c + R)) := by
        refine continuousOn_const.div (Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).continuousOn fun t ht => ?_
        have hpos_tc : 0 < t - c := by
          have : 0 < R / ((n + 2 : ℕ) : ℝ) := by positivity
          linarith [ht.1]
        exact (Real.sqrt_pos.mpr (by rw [abs_of_pos hpos_tc]; exact hpos_tc)).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · refine Filter.Eventually.of_forall fun n => ?_
      have hε_pos : 0 < R / ((n + 2 : ℕ) : ℝ) := by positivity
      have hε_le : R / ((n + 2 : ℕ) : ℝ) ≤ R := div_le_self hR.le (by exact_mod_cast (by omega : 1 ≤ n + 2))
      have hnn : ∀ t ∈ Set.Ioc (c + R / ((n + 2 : ℕ) : ℝ)) (c + R),
          ‖1 / Real.sqrt |t - c|‖ = 1 / Real.sqrt (t - c) := fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (by linarith [ht.1])]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hnn,
        ← intervalIntegral.integral_of_le (by linarith)]
      have hderiv : ∀ t ∈ Set.uIcc (c + R / ((n + 2 : ℕ) : ℝ)) (c + R),
          HasDerivAt (fun x : ℝ => 2 * Real.sqrt (x - c)) (1 / Real.sqrt (t - c)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have htc : 0 < t - c := by linarith [ht.1]
        have h1 := ((Real.hasDerivAt_sqrt htc.ne').comp t ((hasDerivAt_id t).sub_const c)).const_mul 2
        refine h1.congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr htc).ne']
      have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (t - c))
          (Set.uIcc (c + R / ((n + 2 : ℕ) : ℝ)) (c + R)) := by
        refine continuousOn_const.div (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have h1 : c + R - c = R := by ring
      rw [h1]
      linarith [Real.sqrt_nonneg (c + R / ((n + 2 : ℕ) : ℝ) - c)]
  have hneg : IntegrableOn (fun t : ℝ => 1 / Real.sqrt |t - c|) (Set.Ioc (c - R) c) volume := by
    have hb_tend : Tendsto (fun n : ℕ => c - R / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 c) := by
      have h0 : Tendsto (fun n : ℕ => R / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa [sub_zero] using tendsto_const_nhds.sub h0
    refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := 2 * Real.sqrt R)
      (l := atTop) (a := fun _ : ℕ => c - R) (b := fun n : ℕ => c - R / ((n + 2 : ℕ) : ℝ))
      (fun n => ?_) tendsto_const_nhds hb_tend ?_
    · have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt |t - c|)
          (Set.Icc (c - R) (c - R / ((n + 2 : ℕ) : ℝ))) := by
        refine continuousOn_const.div (Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).continuousOn fun t ht => ?_
        have hpos_ct : 0 < c - t := by
          have : 0 < R / ((n + 2 : ℕ) : ℝ) := by positivity
          linarith [ht.2]
        exact (Real.sqrt_pos.mpr (by rw [abs_of_neg (by linarith), neg_sub]; exact hpos_ct)).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · refine Filter.Eventually.of_forall fun n => ?_
      have hε_pos : 0 < R / ((n + 2 : ℕ) : ℝ) := by positivity
      have hε_le : R / ((n + 2 : ℕ) : ℝ) ≤ R := div_le_self hR.le (by exact_mod_cast (by omega : 1 ≤ n + 2))
      have hnn : ∀ t ∈ Set.Ioc (c - R) (c - R / ((n + 2 : ℕ) : ℝ)),
          ‖1 / Real.sqrt |t - c|‖ = 1 / Real.sqrt (c - t) := fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_neg (by linarith [ht.2]), neg_sub]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hnn,
        ← intervalIntegral.integral_of_le (by linarith)]
      have hderiv : ∀ t ∈ Set.uIcc (c - R) (c - R / ((n + 2 : ℕ) : ℝ)),
          HasDerivAt (fun x : ℝ => -(2 * Real.sqrt (c - x))) (1 / Real.sqrt (c - t)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have hct : 0 < c - t := by linarith [ht.2]
        have h1 := (((Real.hasDerivAt_sqrt hct.ne').comp t ((hasDerivAt_const t c).sub (hasDerivAt_id t))).const_mul 2).neg
        refine h1.congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hct).ne']
        ring
      have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (c - t))
          (Set.uIcc (c - R) (c - R / ((n + 2 : ℕ) : ℝ))) := by
        refine continuousOn_const.div (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact (Real.sqrt_pos.mpr (by linarith [ht.2])).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have h1 : c - (c - R) = R := by ring
      rw [h1]
      linarith [Real.sqrt_nonneg (c - (c - R / ((n + 2 : ℕ) : ℝ)))]
  have hunion : IntegrableOn (fun t : ℝ => 1 / Real.sqrt |t - c|) (Set.Ioc (c - R) (c + R)) volume := by
    have heq : Set.Ioc (c - R) (c + R) = Set.Ioc (c - R) c ∪ Set.Ioc c (c + R) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    rw [heq]; exact hneg.union hpos
  refine hunion.mono_set fun t ht => ?_
  simp only [Set.mem_Ioc] at ht ⊢
  have ha_le : |a - c| < R := by dsimp [R]; linarith [le_max_left |a - c| |b - c|]
  have hb_le : |b - c| < R := by dsimp [R]; linarith [le_max_right |a - c| |b - c|]
  constructor
  · linarith [(abs_lt.mp ha_le).1, ht.1]
  · linarith [(abs_lt.mp hb_le).2, ht.2]

private lemma abs_log_le_inv_sqrt_add {x : ℝ} (hx : 0 < x) :
    |Real.log x| ≤ 2 / Real.sqrt x + x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    linarith [Real.log_le_sub_one_of_pos hx, show (0 : ℝ) ≤ 2 / Real.sqrt x by positivity]
  · rw [abs_of_nonpos (Real.log_nonpos hx.le hx1.le)]
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have h1 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : -Real.log x = 2 * Real.log (1 / Real.sqrt x) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hx.le]; ring
    have h3 : 2 * (1 / Real.sqrt x) = 2 / Real.sqrt x := by ring
    linarith

private lemma compact_interval_dominated {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∃ G : ℝ → ℝ,
      IntegrableOn G (Set.Ioc δ R) volume ∧
      (∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioc δ R), riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioc δ R),
          |Real.log ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖| ≤ G t := by
  -- Upper half-plane U = {z : ℂ | 0 < z.im} is open, convex (hence preconnected), and misses 1
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp; exact hy
    · nlinarith [hx, hy, hb]
  have hU_an : AnalyticOnNhd ℂ riemannZeta U := by
    intro z hz
    have hne1 : z ≠ 1 := by intro h; subst h; simp [U] at hz
    have hdiff : DifferentiableOn ℂ riemannZeta U := fun w hw =>
      (differentiableAt_riemannZeta (fun h => by subst h; simp [U] at hw)).differentiableWithinAt
    exact hdiff.analyticAt (hU_open.mem_nhds hz)
  have hzeta_not_ev0 : ∀ t₀ : ℝ, 0 < t₀ →
      ¬ (∀ᶠ z in 𝓝 ((1 / 2 : ℂ) + (t₀ : ℂ) * I), riemannZeta z = 0) := by
    intro t₀ ht₀ hev0
    have hmem : (1 / 2 : ℂ) + (t₀ : ℂ) * I ∈ U := by simp [U, ht₀]
    have hzero_on := hU_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conv.isPreconnected hmem hev0
    have h2I_mem : (2 : ℂ) + I ∈ U := by simp [U]
    have h2I_zero : riemannZeta ((2 : ℂ) + I) = 0 := hzero_on h2I_mem
    have h2I_slit := riemannZeta_mem_slitPlane_of_two_le_re (s := (2 : ℂ) + I) (by simp)
    exact Complex.slitPlane_ne_zero h2I_slit h2I_zero
  -- Local factorization at each t₀ ∈ [δ, R]
  have hlocal : ∀ t₀ ∈ Set.Icc δ R, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), t ≠ t₀ → riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ r → ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), t ≠ t₀ →
        |Real.log ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖| ≤
          C + (n : ℝ) * (2 / Real.sqrt |t - t₀| + |t - t₀|)) := by
    intro t₀ ht₀
    let z₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℂ) * I
    have hz₀_U : z₀ ∈ U := by simp [U, z₀]; linarith [ht₀.1]
    have han : AnalyticAt ℂ riemannZeta z₀ := hU_an z₀ hz₀_U
    obtain ⟨n, h, hh_an, hh_ne, hfac⟩ :=
      (han.exists_eventuallyEq_pow_smul_nonzero_iff).mpr (hzeta_not_ev0 t₀ (by linarith [ht₀.1]))
    have hh_pos : 0 < ‖h z₀‖ := norm_pos_iff.mpr hh_ne
    have hh_cont : ContinuousAt (fun z => ‖h z‖) z₀ := hh_an.continuousAt.norm
    have hball_ev : ∀ᶠ z in 𝓝 z₀,
        riemannZeta z = (z - z₀) ^ n * h z ∧ ‖h z₀‖ / 2 ≤ ‖h z‖ ∧ ‖h z‖ ≤ 2 * ‖h z₀‖ := by
      have h1 : ∀ᶠ z in 𝓝 z₀, ‖h z₀‖ / 2 < ‖h z‖ := hh_cont.eventually (Ioi_mem_nhds (by linarith))
      have h2 : ∀ᶠ z in 𝓝 z₀, ‖h z‖ < 2 * ‖h z₀‖ := hh_cont.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hfac, h1, h2] with z hz1 hz2 hz3
      exact ⟨by simpa [smul_eq_mul] using hz1, hz2.le, hz3.le⟩
    rw [Metric.eventually_nhds_iff] at hball_ev
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hball_ev
    let r : ℝ := min (r₁ / 2) (1 / 4)
    have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
    have hr_le : r ≤ 1 / 4 := min_le_right _ _
    have h2r_le : 2 * r ≤ r₁ := by dsimp [r]; linarith [min_le_left (r₁ / 2) (1 / 4 : ℝ)]
    let C : ℝ := max |Real.log (‖h z₀‖ / 2)| |Real.log (2 * ‖h z₀‖)|
    have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
    refine ⟨r, hr_pos, hr_le, n, C, hC_nn, ?_, ?_⟩
    · intro t ht hne
      let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
      have hdist : dist z z₀ < r₁ := by
        rw [dist_eq_norm]
        have hsub : z - z₀ = ((t - t₀ : ℝ) : ℂ) * I := by dsimp [z, z₀]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        have : |t - t₀| < r := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith
      obtain ⟨heq, hlo, _⟩ := hr₁ hdist
      rw [heq]
      have hz_ne : z - z₀ ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp [z, z₀] at this; exact hne (by linarith)
      exact mul_ne_zero (pow_ne_zero n hz_ne) (norm_pos_iff.mp (by linarith))
    · intro ε hε0 hεr t ht hne
      let z : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I
      have ht_abs : |t - t₀| < r := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub : z - z₀ = (ε : ℂ) + ((t - t₀ : ℝ) : ℂ) * I := by dsimp [z, z₀]; push_cast; ring
      have hnorm_le : ‖z - z₀‖ < 2 * r := by
        rw [hsub]
        calc ‖(ε : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖
            ≤ ‖(ε : ℂ)‖ + ‖((t - t₀ : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = ε + |t - t₀| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hε0]
          _ < 2 * r := by linarith
      have hnorm_ge : |t - t₀| ≤ ‖z - z₀‖ := by
        have him : (z - z₀).im = t - t₀ := by rw [hsub]; simp
        rw [← him]; exact Complex.abs_im_le_norm _
      have ht_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hnorm_pos : 0 < ‖z - z₀‖ := lt_of_lt_of_le ht_pos hnorm_ge
      have hnorm_lt1 : ‖z - z₀‖ ≤ 1 := by linarith
      obtain ⟨heq, hlo, hhi⟩ := hr₁ (by rw [dist_eq_norm]; linarith)
      have hhz_pos : 0 < ‖h z‖ := by linarith
      have hlog_h : |Real.log ‖h z‖| ≤ C := by
        have h1 : Real.log (‖h z₀‖ / 2) ≤ Real.log ‖h z‖ := Real.log_le_log (by positivity) hlo
        have h2 : Real.log ‖h z‖ ≤ Real.log (2 * ‖h z₀‖) := Real.log_le_log hhz_pos hhi
        rw [abs_le]
        constructor
        · linarith [(abs_le.mp (le_max_left |Real.log (‖h z₀‖ / 2)| |Real.log (2 * ‖h z₀‖)|)).1]
        · linarith [(abs_le.mp (le_max_right |Real.log (‖h z₀‖ / 2)| |Real.log (2 * ‖h z₀‖)|)).2]
      have hlog_z : |Real.log ‖z - z₀‖| ≤ |Real.log (|t - t₀|)| := by
        have hle1 : |t - t₀| ≤ 1 := by linarith
        rw [abs_of_nonpos (Real.log_nonpos hnorm_pos.le hnorm_lt1),
          abs_of_nonpos (Real.log_nonpos ht_pos.le hle1)]
        linarith [Real.log_le_log ht_pos hnorm_ge]
      rw [heq, norm_mul, norm_pow, Real.log_mul (pow_pos hnorm_pos n).ne' hhz_pos.ne', Real.log_pow]
      calc |(n : ℝ) * Real.log ‖z - z₀‖ + Real.log ‖h z‖|
          ≤ |(n : ℝ) * Real.log ‖z - z₀‖| + |Real.log ‖h z‖| := abs_add_le _ _
        _ = (n : ℝ) * |Real.log ‖z - z₀‖| + |Real.log ‖h z‖| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        _ ≤ (n : ℝ) * |Real.log (|t - t₀|)| + C := by gcongr
        _ ≤ (n : ℝ) * (2 / Real.sqrt |t - t₀| + |t - t₀|) + C := by
            gcongr; exact abs_log_le_inv_sqrt_add ht_pos
        _ = C + (n : ℝ) * (2 / Real.sqrt |t - t₀| + |t - t₀|) := by ring
  -- Choose local data via Classical.choose and extract finite subcover of [δ, R]
  choose r hr_pos hr_le n C hC_nn hne0 hbd using hlocal
  have hcover : Set.Icc δ R ⊆ ⋃ (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc δ R), Set.Ioo (t₀ - r t₀ ht₀) (t₀ + r t₀ ht₀) := by
    intro t ht
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    exact ⟨t, ht, by linarith [hr_pos t ht], by linarith [hr_pos t ht]⟩
  have hcover' : Set.Icc δ R ⊆ ⋃ p : Set.Icc δ R, Set.Ioo (p.1 - r p.1 p.2) (p.1 + r p.1 p.2) := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, by simp only [Set.mem_Ioo]; exact ⟨by linarith [hr_pos t ht], by linarith [hr_pos t ht]⟩⟩
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : Set.Icc δ R => Set.Ioo (p.1 - r p.1 p.2) (p.1 + r p.1 p.2))
    (fun _ => isOpen_Ioo) hcover'
  have hS_ne : S.Nonempty := by
    have hδ_mem : δ ∈ Set.Icc δ R := ⟨le_rfl, hδR.le⟩
    have hmem := hS_cov hδ_mem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, _⟩ := hmem
    exact ⟨p, hp⟩
  let ε₀ : ℝ := min (1 / 4) (S.inf' hS_ne fun p => r p.1 p.2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) ((Finset.lt_inf'_iff hS_ne).mpr fun p _ => hr_pos p.1 p.2)
  have hε₀_le : ε₀ ≤ 1 / 4 := min_le_left _ _
  let G : ℝ → ℝ := fun t => ∑ p ∈ S, (C p.1 p.2 + (n p.1 p.2 : ℝ) * (2 / Real.sqrt |t - p.1| + |t - p.1|))
  have hG_int : IntegrableOn G (Set.Ioc δ R) volume := by
    refine MeasureTheory.integrable_finsetSum S fun p _ => ?_
    have h1 : IntegrableOn (fun _ : ℝ => C p.1 p.2) (Set.Ioc δ R) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h2 : IntegrableOn (fun t : ℝ => 2 / Real.sqrt |t - p.1|) (Set.Ioc δ R) volume := by
      have heq : (fun t : ℝ => 2 / Real.sqrt |t - p.1|) = fun t : ℝ => 2 * (1 / Real.sqrt |t - p.1|) := by
        ext t; ring
      rw [heq]
      exact (integrableOn_inv_sqrt_abs_sub δ R p.1).const_mul 2
    have h3 : IntegrableOn (fun t : ℝ => |t - p.1|) (Set.Ioc δ R) volume :=
      ((Continuous.abs (continuous_id.sub continuous_const)).continuousOn (s := Set.Icc δ R)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact h1.add ((h2.add h3).const_mul _)
  -- Finite set of centers has measure zero
  let E : Set ℝ := (S.image Subtype.val : Set ℝ)
  have hE_null : volume E = 0 := Set.Finite.measure_zero (Finset.finite_toSet _) volume
  have hnot_E : ∀ᵐ t ∂volume.restrict (Set.Ioc δ R), t ∉ E :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_null)
  refine ⟨ε₀, hε₀_pos, hε₀_le, G, hG_int, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot_E] with t ht htE
    have hcov := hS_cov (Set.Ioc_subset_Icc_self ht)
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨p, hpS, htp⟩ := hcov
    have hne : t ≠ p.1 := fun h => htE (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hpS, h.symm⟩))
    exact hne0 p.1 p.2 t htp hne
  · intro ε hε0 hε_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot_E] with t ht htE
    have hcov := hS_cov (Set.Ioc_subset_Icc_self ht)
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨p, hpS, htp⟩ := hcov
    have hne : t ≠ p.1 := fun h => htE (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hpS, h.symm⟩))
    have hε_r : ε ≤ r p.1 p.2 :=
      hε_le.trans ((min_le_right _ _).trans (Finset.inf'_le (fun q : Set.Icc δ R => r q.1 q.2) hpS))
    have hterm := hbd p.1 p.2 ε hε0 hε_r t htp hne
    have hterm_le : C p.1 p.2 + (n p.1 p.2 : ℝ) * (2 / Real.sqrt |t - p.1| + |t - p.1|) ≤ G t := by
      dsimp [G]
      exact Finset.single_le_sum
        (f := fun q : Set.Icc δ R => C q.1 q.2 + (n q.1 q.2 : ℝ) * (2 / Real.sqrt |t - q.1| + |t - q.1|))
        (fun q _ => by have := hC_nn q.1 q.2; positivity) hpS
    exact hterm.trans hterm_le

/-! ### Hypotheses and main reduction theorem -/

/-- Hypothesis 1: the Riemann Hypothesis (exact Mathlib statement). -/
def H1 : Prop :=
  RiemannHypothesis

/-- Hypothesis 2: unconditional analytic inputs for `oeis-a335263`:
1. `ζ(1/2) < 0` and `(ζ'(1/2) / ζ(1/2)).re = π/4 + γ/2 + log(8π)/2`,
2. polynomial growth `‖ζ(s)‖ ≤ C (1 + ‖s‖)²` on `Re s ≥ 1/2, ‖s - 1‖ ≥ 1`,
3. uniform unit-interval `L¹` bound `∫_T^{T+1} |log ‖ζ(σ + it)‖| dt ≤ C log T`
   for `1/2 ≤ σ ≤ 1` and `T ≥ 4`. -/
def H2 : Prop :=
  ((riemannZeta (1 / 2 : ℂ)).re < 0 ∧
    (deriv riemannZeta (1 / 2 : ℂ) / riemannZeta (1 / 2 : ℂ)).re =
      Real.pi / 4 + Real.eulerMascheroniConstant / 2 + Real.log (8 * Real.pi) / 2) ∧
  (∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2) ∧
  (∃ C > 0, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ T : ℝ, 4 ≤ T →
    IntegrableOn (fun t : ℝ => |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖|)
      (Set.Icc T (T + 1)) volume ∧
    ∫ t in Set.Icc T (T + 1), |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤ C * Real.log T)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335263.main := by
  intro hRH h2
  rcases h2 with ⟨⟨hneg, hlogderiv_half⟩, hPoly, hL1⟩
  let h : ℝ → ℝ → ℝ := fun σ t =>
    Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (σ : ℂ)‖) * (1 / t ^ 2)
  obtain ⟨δ, hδ_pos, hδ_le, M₀, hM₀_nn, hloc_nz, hloc_bd⟩ := local_origin_dominated hneg
  obtain ⟨C_tail, hC_tail_pos, htail⟩ := zeta_tail_integrable_and_bound hL1
  -- Uniform bound on |log ‖ζ(σ)‖| for σ ∈ [1/2, 1/2 + δ]
  have hB_unif : ∃ B_max : ℝ, 0 ≤ B_max ∧ ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + δ),
      |Real.log ‖riemannZeta (σ : ℂ)‖| ≤ B_max := by
    have hcont : ContinuousOn (fun σ : ℝ => Real.log ‖riemannZeta (σ : ℂ)‖) (Set.Icc (1 / 2) (1 / 2 + δ)) := by
      intro σ hσ
      have hne1 : (σ : ℂ) ≠ 1 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith [hσ.2]
      have hz_ne : riemannZeta (σ : ℂ) ≠ 0 := by
        have hre := (hloc_nz σ hσ.1 hσ.2).1
        intro h0; rw [h0] at hre; simp at hre
      have h1 : ContinuousAt (fun x : ℝ => ‖riemannZeta (x : ℂ)‖) σ :=
        ((differentiableAt_riemannZeta hne1).continuousAt.comp
          (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt).norm
      exact ((Real.continuousAt_log (norm_pos_iff.mpr hz_ne).ne').comp
        (f := fun x : ℝ => ‖riemannZeta (x : ℂ)‖) h1).continuousWithinAt
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max B 0, le_max_right _ _, fun σ hσ => ?_⟩
    have hle := (hB σ hσ).trans (le_max_left B 0)
    rwa [Real.norm_eq_abs] at hle
  obtain ⟨B_max, hB_max_nn, hB_max⟩ := hB_unif
  -- Helper: AEStronglyMeasurable of h σ on Ioi 0
  have hmeas_Ioi : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 / 2 + δ →
      AEStronglyMeasurable (h σ) (volume.restrict (Set.Ioi 0)) := by
    intro σ hσ0 hσ1
    have hcont_zeta : ContinuousOn (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) (Set.Ioi 0) := by
      intro t ht
      have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith [Set.mem_Ioi.mp ht]
      have hc_line : ContinuousAt (fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) t := by fun_prop
      exact ((differentiableAt_riemannZeta hne1).continuousAt.comp
        (f := fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) hc_line).continuousWithinAt
    exact ((Real.measurable_log.comp_aemeasurable
      ((hcont_zeta.aestronglyMeasurable measurableSet_Ioi).aemeasurable.norm.div_const _)).mul
      (by fun_prop : Measurable fun t : ℝ => 1 / t ^ 2).aemeasurable).aestronglyMeasurable
  -- Integrability of h (1/2) on Ioi 0
  have h_half_int : IntegrableOn (h (1 / 2)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (h (1 / 2)) (Set.Ioc 0 δ) volume := by
      refine (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).mono'
        ((hmeas_Ioi (1 / 2) le_rfl (by linarith)).mono_set Set.Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      exact hloc_bd (1 / 2) le_rfl (by linarith) t ht
    obtain ⟨ε₁, hε₁_pos, _, G₁, hG₁_int, _, hG₁_bd⟩ := compact_interval_dominated hδ_pos (by linarith : δ < 4)
    have h2 : IntegrableOn (h (1 / 2)) (Set.Ioc δ 4) volume := by
      have hdom : IntegrableOn (fun t : ℝ => (G₁ t + B_max) / δ ^ 2) (Set.Ioc δ 4) volume :=
        (hG₁_int.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const (δ ^ 2)
      refine hdom.mono' ((hmeas_Ioi (1 / 2) le_rfl (by linarith)).mono_set
        (fun t ht => by simp only [Set.mem_Ioc, Set.mem_Ioi] at ht ⊢; linarith)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hG₁_bd 0 le_rfl hε₁_pos.le] with t ht hGt
      have h12c : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      have hBhalf : |Real.log ‖riemannZeta (1 / 2 : ℂ)‖| ≤ B_max := by
        simpa [h12c] using hB_max (1 / 2) ⟨le_rfl, by linarith⟩
      have hlog_le : |Real.log (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (1 / 2 : ℂ)‖)| ≤
          G₁ t + B_max := by
        have hsub := abs_log_div_le ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ‖riemannZeta (1 / 2 : ℂ)‖
        have hG0 : |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖| ≤ G₁ t := by
          simpa using hGt
        linarith
      have hinv_le : 1 / t ^ 2 ≤ 1 / δ ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1])
      rw [Real.norm_eq_abs]
      dsimp [h]
      rw [h12c, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ 2)]
      have hG1_nn : 0 ≤ G₁ t + B_max := le_trans (abs_nonneg _) hlog_le
      calc |Real.log (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (1 / 2 : ℂ)‖)| * (1 / t ^ 2)
          ≤ (G₁ t + B_max) * (1 / δ ^ 2) := by gcongr
        _ = (G₁ t + B_max) / δ ^ 2 := by ring
    have h3 : IntegrableOn (h (1 / 2)) (Set.Ioi (4 : ℝ)) volume :=
      (htail (1 / 2) le_rfl (by norm_num) 4 le_rfl).1
    have hunion : Set.Ioi (0 : ℝ) = (Set.Ioc 0 δ ∪ Set.Ioc δ 4) ∪ Set.Ioi 4 := by
      rw [Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le (by linarith), Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
    rw [hunion]
    exact (h1.union h2).union h3
  -- Convergence of ∫_{Ioi 0} h (1/2 + ε) → ∫_{Ioi 0} h (1/2) as ε → 0⁺
  have hint_lim : Tendsto (fun ε : ℝ => ∫ t in Set.Ioi (0 : ℝ), h (1 / 2 + ε) t)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), h (1 / 2) t)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    -- Pick integer N ≥ 4 so tail bound ≤ η / 4 uniformly for σ ∈ [1/2, 1/2 + δ]
    let M_t : ℝ := C_tail * (1 + B_max)
    have hMt_pos : 0 < M_t := by dsimp [M_t]; positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 * M_t / η) ^ 2)
    let N : ℕ := max N₀ 4
    have hN4 : 4 ≤ N := le_max_right _ _
    have hN_tail : M_t / Real.sqrt (N : ℝ) ≤ η / 4 := by
      have hN_gt : (4 * M_t / η) ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 4)
      have hsq : 4 * M_t / η < Real.sqrt (N : ℝ) := by
        rw [Real.lt_sqrt (by positivity)]; exact hN_gt
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
      rw [div_le_iff₀ hsq_pos]
      have h1 : 4 * M_t < Real.sqrt (N : ℝ) * η := (div_lt_iff₀ hη).mp hsq
      linarith
    have htail_small : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 / 2 + δ →
        |∫ t in Set.Ioi (N : ℝ), h σ t| ≤ η / 4 := by
      intro σ hσ0 hσ1
      have hσ_le1 : σ ≤ 1 := by linarith
      have htb := (htail σ hσ0 hσ_le1 N hN4).2
      have hBσ := hB_max σ ⟨hσ0, hσ1⟩
      calc |∫ t in Set.Ioi (N : ℝ), h σ t|
          ≤ ∫ t in Set.Ioi (N : ℝ), |h σ t| := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ C_tail * (1 + |Real.log ‖riemannZeta (σ : ℂ)‖|) / Real.sqrt (N : ℝ) := htb
        _ ≤ M_t / Real.sqrt (N : ℝ) := by dsimp [M_t]; gcongr
        _ ≤ η / 4 := hN_tail
    -- Dominated convergence on Ioc 0 N
    have hδN : δ < (N : ℝ) := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    obtain ⟨ε₁, hε₁_pos, _, G, hG_int, hnz_ae, hG_bd⟩ := compact_interval_dominated hδ_pos hδN
    let ε₂ : ℝ := min δ ε₁
    have hε₂_pos : 0 < ε₂ := lt_min hδ_pos hε₁_pos
    have hε₂_le_δ : ε₂ ≤ δ := min_le_left _ _
    have hε₂_le_ε₁ : ε₂ ≤ ε₁ := min_le_right _ _
    let H_dom : ℝ → ℝ := fun t => if t ≤ δ then M₀ else (G t + B_max) / δ ^ 2
    have hH_dom_int : IntegrableOn H_dom (Set.Ioc 0 (N : ℝ)) volume := by
      have hunion : Set.Ioc (0 : ℝ) (N : ℝ) = Set.Ioc 0 δ ∪ Set.Ioc δ (N : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le hδN.le).symm
      rw [hunion]
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).congr_fun (fun t ht => ?_) measurableSet_Ioc
        dsimp [H_dom]; rw [if_pos ht.2]
      · have hdom2 : IntegrableOn (fun t : ℝ => (G t + B_max) / δ ^ 2) (Set.Ioc δ (N : ℝ)) volume :=
          (hG_int.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const (δ ^ 2)
        refine hdom2.congr_fun (fun t ht => ?_) measurableSet_Ioc
        dsimp [H_dom]; rw [if_neg (not_le.mpr ht.1)]
    have hIoc_lim : Tendsto (fun ε : ℝ => ∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2 + ε) t)
        (𝓝[>] 0) (𝓝 (∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2) t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence H_dom ?_ ?_ hH_dom_int ?_
      · filter_upwards [Ioo_mem_nhdsGT hε₂_pos] with ε hε
        exact (hmeas_Ioi (1 / 2 + ε) (by linarith [hε.1]) (by linarith [hε.2])).mono_set Set.Ioc_subset_Ioi_self
      · filter_upwards [Ioo_mem_nhdsGT hε₂_pos] with ε hε
        have hunion : Set.Ioc (0 : ℝ) (N : ℝ) = Set.Ioc 0 δ ∪ Set.Ioc δ (N : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le hδN.le).symm
        rw [hunion, MeasureTheory.ae_restrict_union_iff]
        constructor
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs]; dsimp [H_dom]; rw [if_pos ht.2]
          exact hloc_bd (1 / 2 + ε) (by linarith [hε.1]) (by linarith [hε.2]) t ht
        · filter_upwards [ae_restrict_mem measurableSet_Ioc, hG_bd ε hε.1.le (by linarith [hε.2])] with t ht hGt
          rw [Real.norm_eq_abs]; dsimp [H_dom]; rw [if_neg (not_le.mpr ht.1)]
          have hBσ : |Real.log ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ))‖| ≤ B_max :=
            hB_max (1 / 2 + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩
          have hlog_le : |Real.log (‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ /
              ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ))‖)| ≤ G t + B_max := by
            have hsub := abs_log_div_le ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖
              ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ))‖
            linarith
          have hinv_le : 1 / t ^ 2 ≤ 1 / δ ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1])
          dsimp [h]
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ 2)]
          have hG_nn : 0 ≤ G t + B_max := le_trans (abs_nonneg _) hlog_le
          calc |Real.log (‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ /
                ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ))‖)| * (1 / t ^ 2)
              ≤ (G t + B_max) * (1 / δ ^ 2) := by gcongr
            _ = (G t + B_max) / δ ^ 2 := by ring
      · have hunion : Set.Ioc (0 : ℝ) (N : ℝ) = Set.Ioc 0 δ ∪ Set.Ioc δ (N : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le hδN.le).symm
        have hnz_Ioc : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioc 0 (N : ℝ)),
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
          rw [hunion, MeasureTheory.ae_restrict_union_iff]
          exact ⟨by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            simpa using (hloc_nz (1 / 2) le_rfl (by linarith)).2 t (by rw [abs_of_pos ht.1]; exact ht.2),
            hnz_ae⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hnz_Ioc] with t ht hzt_ne
        have hne1_t : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith [ht.1]
        have hne1_0 : (1 / 2 : ℂ) ≠ 1 := by norm_num
        have hz0_ne : riemannZeta (1 / 2 : ℂ) ≠ 0 := riemannZeta_half_ne_zero hneg
        have hcont_num : ContinuousAt (fun ε : ℝ => ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖) 0 := by
          have hc : ContinuousAt (fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) 0 := by fun_prop
          have h0 : ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I = (1 / 2 : ℂ) + (t : ℂ) * I := by simp
          have hz : ContinuousAt riemannZeta (((1 / 2 + (0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) := by
            rw [h0]; exact (differentiableAt_riemannZeta hne1_t).continuousAt
          exact (hz.comp (f := fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) hc).norm
        have hcont_den : ContinuousAt (fun ε : ℝ => ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ))‖) 0 := by
          have hc : ContinuousAt (fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ)) 0 := by fun_prop
          have h0 : ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by simp
          have hz : ContinuousAt riemannZeta ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) := by
            rw [h0]; exact (differentiableAt_riemannZeta hne1_0).continuousAt
          exact (hz.comp (f := fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ)) hc).norm
        have hcont_rat : ContinuousAt (fun ε : ℝ =>
            ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ))‖) 0 :=
          hcont_num.div hcont_den (by simpa using norm_pos_iff.mpr hz0_ne |>.ne')
        have hrat0_ne : ‖riemannZeta (((1 / 2 + (0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I)‖ /
            ‖riemannZeta (((1 / 2 + (0 : ℝ) : ℝ) : ℂ))‖ ≠ 0 := by
          simp only [add_zero, ofReal_div, ofReal_one, ofReal_ofNat]
          exact div_ne_zero (norm_pos_iff.mpr hzt_ne).ne' (norm_pos_iff.mpr hz0_ne).ne'
        have hcont_h : ContinuousAt (fun ε : ℝ => h (1 / 2 + ε) t) 0 :=
          ((Real.continuousAt_log hrat0_ne).comp
            (f := fun ε : ℝ => ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ /
              ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ))‖) hcont_rat).mul continuousAt_const
        have htend : Tendsto (fun ε : ℝ => h (1 / 2 + ε) t) (𝓝[>] 0) (𝓝 (h (1 / 2 + 0) t)) :=
          hcont_h.tendsto.mono_left nhdsWithin_le_nhds
        simpa [add_zero] using htend
    have hIoc_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |(∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2 + ε) t) - (∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2) t)| < η / 2 := by
      have h1 := (Metric.tendsto_nhds.mp hIoc_lim) (η / 2) (by linarith)
      filter_upwards [h1] with ε hε
      simpa [Real.dist_eq] using hε
    filter_upwards [Ioo_mem_nhdsGT hε₂_pos, hIoc_ev] with ε hε hIoc_lt
    have hε_int : IntegrableOn (h (1 / 2 + ε)) (Set.Ioi 0) volume :=
      (shifted_integral_eq hRH hneg hPoly hL1 hε.1 (by linarith [hε.2])).1
    have hsplit_eq : ∀ f : ℝ → ℝ, IntegrableOn f (Set.Ioi 0) volume →
        ∫ t in Set.Ioi (0 : ℝ), f t =
          (∫ t in Set.Ioc 0 (N : ℝ), f t) + ∫ t in Set.Ioi (N : ℝ), f t := by
      intro f hf
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by positivity)).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (N : ℝ)) (Set.Ioi (N : ℝ)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by simp only [Set.mem_Ioc, Set.mem_Ioi] at ht1 ht2; linarith
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi (by positivity)))]
    rw [Real.dist_eq, hsplit_eq _ hε_int, hsplit_eq _ h_half_int]
    have htail_ε := htail_small (1 / 2 + ε) (by linarith [hε.1]) (by linarith [hε.2])
    have htail_0 := htail_small (1 / 2) le_rfl (by linarith)
    calc |(∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2 + ε) t) + (∫ t in Set.Ioi (N : ℝ), h (1 / 2 + ε) t) -
          ((∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2) t) + (∫ t in Set.Ioi (N : ℝ), h (1 / 2) t))|
        = |((∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2 + ε) t) - (∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2) t)) +
            ((∫ t in Set.Ioi (N : ℝ), h (1 / 2 + ε) t) - (∫ t in Set.Ioi (N : ℝ), h (1 / 2) t))| := by
          ring_nf
      _ ≤ |(∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2 + ε) t) - (∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2) t)| +
          |(∫ t in Set.Ioi (N : ℝ), h (1 / 2 + ε) t) - (∫ t in Set.Ioi (N : ℝ), h (1 / 2) t)| :=
          abs_add_le _ _
      _ ≤ |(∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2 + ε) t) - (∫ t in Set.Ioc 0 (N : ℝ), h (1 / 2) t)| +
          (|∫ t in Set.Ioi (N : ℝ), h (1 / 2 + ε) t| + |∫ t in Set.Ioi (N : ℝ), h (1 / 2) t|) := by
          gcongr; exact abs_sub _ _
      _ < η / 2 + (η / 4 + η / 4) := by linarith
      _ = η := by ring
  -- Limit of the RHS of shifted_integral_eq as ε → 0⁺
  have hrhs_lim : Tendsto (fun ε : ℝ =>
      1 / (1 - (1 / 2 + ε)) - (1 / 2 : ℝ) * (deriv riemannZeta ((1 / 2 + ε : ℝ) : ℂ) /
        riemannZeta ((1 / 2 + ε : ℝ) : ℂ)).re)
      (𝓝[>] 0) (𝓝 (2 - (1 / 2 : ℝ) * (deriv riemannZeta (1 / 2 : ℂ) / riemannZeta (1 / 2 : ℂ)).re)) := by
    have hcont1 : ContinuousAt (fun ε : ℝ => (1 : ℝ) / (1 - (1 / 2 + ε))) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    have hcont_zeta : ContinuousAt (fun ε : ℝ => riemannZeta ((1 / 2 + ε : ℝ) : ℂ)) 0 := by
      have hne : (1 / 2 : ℂ) ≠ 1 := by norm_num
      have h0 : ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by simp
      have hc : ContinuousAt (fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ)) 0 := by fun_prop
      have hz : ContinuousAt riemannZeta ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) := by
        rw [h0]; exact (differentiableAt_riemannZeta hne).continuousAt
      exact hz.comp (f := fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ)) hc
    have hcont_dzeta : ContinuousAt (fun ε : ℝ => deriv riemannZeta ((1 / 2 + ε : ℝ) : ℂ)) 0 := by
      have hdiff_open : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz =>
        (differentiableAt_riemannZeta hz).differentiableWithinAt
      have hd_cont : ContinuousAt (deriv riemannZeta) (1 / 2 : ℂ) :=
        ((hdiff_open.deriv isOpen_compl_singleton).differentiableAt
          (isOpen_compl_singleton.mem_nhds (by norm_num : (1 / 2 : ℂ) ≠ 1))).continuousAt
      have h0 : ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by simp
      have hc : ContinuousAt (fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ)) 0 := by fun_prop
      have hd : ContinuousAt (deriv riemannZeta) ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) := by
        rw [h0]; exact hd_cont
      exact hd.comp (f := fun ε : ℝ => ((1 / 2 + ε : ℝ) : ℂ)) hc
    have hz0_ne : riemannZeta ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      simpa using riemannZeta_half_ne_zero hneg
    have hcont2 : ContinuousAt (fun ε : ℝ =>
        (1 / 2 : ℝ) * (deriv riemannZeta ((1 / 2 + ε : ℝ) : ℂ) /
          riemannZeta ((1 / 2 + ε : ℝ) : ℂ)).re) 0 :=
      continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (hcont_dzeta.div hcont_zeta hz0_ne))
    have ht : Tendsto (fun ε : ℝ =>
        (1 : ℝ) / (1 - (1 / 2 + ε)) -
          (1 / 2 : ℝ) * (deriv riemannZeta ((1 / 2 + ε : ℝ) : ℂ) /
            riemannZeta ((1 / 2 + ε : ℝ) : ℂ)).re)
        (𝓝[>] 0) (𝓝 ((1 : ℝ) / (1 - (1 / 2 + (0 : ℝ))) -
          (1 / 2 : ℝ) * (deriv riemannZeta ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) /
            riemannZeta ((1 / 2 + (0 : ℝ) : ℝ) : ℂ)).re)) :=
      (hcont1.sub hcont2).tendsto.mono_left nhdsWithin_le_nhds
    have hval : (1 : ℝ) / (1 - (1 / 2 + (0 : ℝ))) -
        (1 / 2 : ℝ) * (deriv riemannZeta ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) /
          riemannZeta ((1 / 2 + (0 : ℝ) : ℝ) : ℂ)).re =
        2 - (1 / 2 : ℝ) * (deriv riemannZeta (1 / 2 : ℂ) / riemannZeta (1 / 2 : ℂ)).re := by
      simp only [add_zero, ofReal_div, ofReal_one, ofReal_ofNat]
      norm_num
    rwa [hval] at ht
  -- Combine both limits using tendsto_nhds_unique
  have hlhs_lim : Tendsto (fun ε : ℝ => -(1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), h (1 / 2 + ε) t)
      (𝓝[>] 0) (𝓝 (-(1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), h (1 / 2) t)) :=
    hint_lim.const_mul (-(1 / Real.pi))
  have hlhs_eq_rhs : (fun ε : ℝ => -(1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), h (1 / 2 + ε) t) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => 1 / (1 - (1 / 2 + ε)) -
        (1 / 2 : ℝ) * (deriv riemannZeta ((1 / 2 + ε : ℝ) : ℂ) / riemannZeta ((1 / 2 + ε : ℝ) : ℂ)).re) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    exact (shifted_integral_eq hRH hneg hPoly hL1 hε.1 hε.2.le).2
  have heq : -(1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), h (1 / 2) t =
      2 - (1 / 2 : ℝ) * (deriv riemannZeta (1 / 2 : ℂ) / riemannZeta (1 / 2 : ℂ)).re :=
    tendsto_nhds_unique (hlhs_lim.congr' hlhs_eq_rhs) hrhs_lim
  change -(1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
      Real.log (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (1 / 2 : ℂ)‖) * (1 / t ^ 2) =
    OMA.S_oeis_a335263.constA
  have hh_half : (fun t : ℝ =>
      Real.log (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ / ‖riemannZeta (1 / 2 : ℂ)‖) * (1 / t ^ 2)) =
      h (1 / 2) := by
    ext t; dsimp [h]; push_cast; rfl
  rw [hh_half, heq, hlogderiv_half, OMA.S_oeis_a335263.constA]
  ring

end OMA.R_oeis_a335263_R1
