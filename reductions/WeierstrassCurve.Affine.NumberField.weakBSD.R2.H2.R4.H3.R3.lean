import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4
import Mathlib

/-!
# A finite Dirichlet-moment criterion for the upper bound at 1

The arithmetic hypothesis uses Euler coefficients in finite sums at 2. A polynomial
clears poles on a disk that reaches 1 without changing the central order. Taylor
translation and the two successive limits identify a nonzero derivative of degree
at most the Mordell-Weil rank. The two remaining hypotheses are absolute convergence
to the left of 2 and noncancellation for an eligible polynomial multiplier.
Every cutoff sum uses only Euler coefficients, polynomial data and the point 2.

The residue and real-approach lemmas are adapted from @ijohanne's merged R2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3

open Filter Topology

private theorem log_derivative_residue (f : ℂ → ℂ) (hm : MeromorphicAt f 1)
    (hf : meromorphicOrderAt f 1 ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - 1) * logDeriv f z) (𝓝[≠] 1)
      (𝓝 ((meromorphicOrderAt f 1).untop₀ : ℂ)) := by
  let m := (meromorphicOrderAt f 1).untop₀
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_ne_top_iff hm).mp hf
  have hlog : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt hne
  have hlim : Tendsto (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z)
      (𝓝[≠] 1) (𝓝 (m : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z) 1 :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    simpa only [sub_self, zero_mul, add_zero] using ht
  apply hlim.congr'
  have hfac' : f =ᶠ[𝓝[≠] 1] fun z => (z-1)^m * g z := hfac
  filter_upwards [logDeriv_congr_nhdsNE hfac', self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hne)] with z he hz ha hn
  have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun u : ℂ => u - 1) z := by fun_prop
  rw [he, logDeriv_mul (f := fun u : ℂ => (u - 1)^m) (g := g) z (zpow_ne_zero _ hbase) hn
    (hd.zpow (Or.inl hbase)) ha.differentiableAt,
    logDeriv_fun_zpow hd m]
  have deriv_sub : deriv (fun u : ℂ => u - 1) z = 1 := by simp
  rw [logDeriv_apply (fun u : ℂ => u - 1), deriv_sub]
  field_simp [hbase]

private theorem real_approach :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hx)


private theorem upper_of_order_le {L : ℂ → ℂ} (hm : MeromorphicAt L 1)
    {m : ℤ} (ho : meromorphicOrderAt L 1 = (m : WithTop ℤ)) (r : ℕ) (h : m ≤ (r : ℤ)) :
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re ≤ (r : ℝ) + 1/2 := by
  have hf : meromorphicOrderAt L 1 ≠ ⊤ := by rw [ho]; exact WithTop.coe_ne_top
  have hlim := (log_derivative_residue L hm hf).comp real_approach
  have hr : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re)
      (𝓝[>] 1) (𝓝 (m : ℝ)) := by
    simpa [Function.comp_def, ho] using
      (Complex.continuous_re.tendsto _).comp hlim
  have hmr : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast h
  have ht : (m : ℝ) < (r : ℝ) + 1/2 := by linarith
  filter_upwards [(tendsto_order.1 hr).2 _ ht] with x hx using hx.le


/-- Multiplying by the negative part of the divisor clears all poles on a disk
containing the translation segment. Normalization removes arbitrary point values
while preserving the central germ. The multiplier is a unit at 1. -/
private theorem clear_poles (L : ℂ → ℂ) (hL : Meromorphic L) (hL2 : AnalyticAt ℂ L 2)
    (m : ℤ) (hm : 0 < m) (ho : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    ∃ (p : Polynomial ℂ) (F : ℂ → ℂ), p.eval 1 ≠ 0 ∧
      AnalyticOnNhd ℂ F (Metric.ball (2 : ℂ) 2) ∧
      (F =ᶠ[𝓝 2] fun z => p.eval z * L z) ∧
      (F =ᶠ[𝓝[≠] 1] fun z => p.eval z * L z) := by
  classical
  let U := Metric.closedBall (2 : ℂ) 2
  have hLU : MeromorphicOn L U := fun z _ => hL z
  let D := MeromorphicOn.divisor L U
  let e (z : ℂ) : ℤ := (-D z).toNat
  have he : Function.HasFiniteSupport e := by
    apply (D.finiteSupport (isCompact_closedBall _ _)).subset
    intro z hz
    contrapose! hz
    simp only [Function.mem_support, not_not] at hz ⊢
    simp [e, hz]
  let s := he.toFinset
  let p : Polynomial ℂ := ∏ z ∈ s, (Polynomial.X - Polynomial.C z)^(-D z).toNat
  have heval : (fun z => p.eval z) = ∏ᶠ t : ℂ, (· - t) ^ e t := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := s)]
    · funext z
      simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Finset.prod_apply]
      apply Finset.prod_congr rfl
      intro t _
      change (z - t)^(-D t).toNat = (z - t)^(((-D t).toNat : ℕ) : ℤ)
      rw [zpow_natCast]
    · rw [Function.FactorizedRational.mulSupport]
      exact he.coe_toFinset.ge
  have h1 : (1 : ℂ) ∈ U := by
    norm_num [U, Metric.mem_closedBall, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num]
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have hp1 : p.eval 1 ≠ 0 := by
    have hv : D 1 = m := by simp [D, MeromorphicOn.divisor_apply hLU h1, ho]
    have he1 : e 1 = 0 := by simp [e, hv, hm.le]
    exact (congrFun heval 1).symm ▸ Function.FactorizedRational.ne_zero he1
  let f := (fun z => p.eval z) * L
  have hf : MeromorphicOn f U := fun z _ =>
    ((p.differentiable.analyticAt z).meromorphicAt).mul (hL z)
  let F := toMeromorphicNFOn f U
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    apply ((meromorphicNFOn_toMeromorphicNFOn f U) hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hf hz]
    change 0 ≤ meromorphicOrderAt ((fun z => p.eval z) * L) z
    rw [meromorphicOrderAt_mul (p.differentiable.analyticAt z).meromorphicAt (hL z),
      heval, Function.FactorizedRational.meromorphicOrderAt_eq e he]
    cases hzord : meromorphicOrderAt L z with
    | top => simp
    | coe v =>
      have hd : D z = v := by simp [D, MeromorphicOn.divisor_apply hLU hz, hzord]
      rw [← WithTop.coe_add]
      change ((0 : ℤ) : WithTop ℤ) ≤ ((e z + v : ℤ) : WithTop ℤ)
      apply WithTop.coe_le_coe.mpr
      dsimp only [e]
      rw [hd]
      omega
  have hf2 : AnalyticAt ℂ f 2 := (p.differentiable.analyticAt 2).mul hL2
  refine ⟨p, F, hp1, hF.mono Metric.ball_subset_closedBall, ?_,
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE h1⟩
  exact ((hF 2 h2).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hf2.continuousAt).mp (hf.toMeromorphicNFOn_eq_self_on_nhdsNE h2)

/-- Eligibility of a multiplier can be tested at 2 alone. A margin in the
Taylor radius makes translation to 1 an interior evaluation. -/
private theorem sampled_series_summable {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball (2 : ℂ) 2)) (hg : F =ᶠ[𝓝 2] G) :
    Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 *
      ((3/2 : ℝ) : ℂ)^n) := by
  have he : (7/2 : ℂ) - 2 = ((3/2 : ℝ) : ℂ) := by norm_num
  have hz : (7/2 : ℂ) ∈ Metric.ball (2 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_eq_norm, he, Complex.norm_real]
    norm_num
  have hs : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 *
      ((3/2 : ℝ) : ℂ)^n) (F (7/2)) := by
    refine (Complex.hasSum_taylorSeries_on_ball hF.differentiableOn hz).congr_fun fun n => ?_
    rw [hg.iteratedDeriv_eq n, he]
    simp only [smul_eq_mul]
    ring
  exact hs.summable

private theorem jet_analytic {F : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ F x) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j F) x := by
  induction j with
  | zero => simpa using h
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- With the inner cutoffs taken first, a fixed positive lower bound on infinitely
many finite sums forces a nonzero central derivative of the analytic representative. -/
private theorem derivative_ne_zero_of_cutoffs {R : ℝ} {F : ℂ → ℂ} (hR : 1 < R)
    (hF : AnalyticOnNhd ℂ F (Metric.ball (2 : ℂ) R))
    (b : ℕ → ℕ → ℂ) (hb : ∀ k, Tendsto (b k) atTop (𝓝 (iteratedDeriv k F 2)))
    (j : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hw : ∃ᶠ N : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
       ε ≤ ‖∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n‖) :
    iteratedDeriv j F 1 ≠ 0 := by
  have h1 : (1 : ℂ) ∈ Metric.ball (2 : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num] using hR
  have hd : DifferentiableOn ℂ (iteratedDeriv j F) (Metric.ball (2 : ℂ) R) :=
    fun z hz => (jet_analytic (hF z hz) j).differentiableAt.differentiableWithinAt
  have hs := Complex.hasSum_taylorSeries_on_ball hd h1
  have hTaylor : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      iteratedDeriv (n+j) F 2 * (-1 : ℂ)^n) (iteratedDeriv j F 1) := by
    refine hs.congr_fun fun n => ?_
    have hiter : iteratedDeriv n (iteratedDeriv j F) = iteratedDeriv (n+j) F := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [hiter]
    simp only [smul_eq_mul, show (1:ℂ)-2 = -1 by norm_num]
    ring
  have hlow : ε ≤ ‖iteratedDeriv j F 1‖ := by
    apply ge_of_tendsto_of_frequently hTaylor.tendsto_sum_nat.norm
    apply hw.mono
    intro N hN
    have hcol : Tendsto (fun X => ∑ n ∈ Finset.range N,
        (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n) atTop
        (𝓝 (∑ n ∈ Finset.range N,
          (n.factorial : ℂ)⁻¹ * iteratedDeriv (n+j) F 2 * (-1 : ℂ)^n)) :=
      tendsto_finsetSum _ fun n _ => ((hb (n+j)).const_mul _).mul_const _
    exact ge_of_tendsto_of_frequently hcol.norm hN
  intro hz
  simpa [hz] using (lt_of_lt_of_le hε hlow)

private theorem central_order_le {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 1)
    {m : ℤ} (hm : meromorphicOrderAt F 1 = (m : WithTop ℤ))
    {j : ℕ} (hj : iteratedDeriv j F 1 ≠ 0) : m ≤ (j : ℤ) := by
  cases h : analyticOrderAt F 1 with
  | top =>
    simp [hF.meromorphicOrderAt_eq, h] at hm
  | coe k =>
    have hk : (k : WithTop ℤ) = (m : WithTop ℤ) := by
      simpa [hF.meromorphicOrderAt_eq, h] using hm
    have hmk : (k : ℤ) = m := by exact_mod_cast hk
    have hw := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp h
    have hkj : k ≤ j := by
      by_contra! hjk
      exact hj (hw.1 j hjk)
    exact hmk ▸ (by exact_mod_cast hkj : (k : ℤ) ≤ (j : ℤ))

/-- Absolute convergence with a margin at the single sampling point 2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeries.abscissaOfAbsConv (fun n => (E.LFunction n : ℂ)) < (2 : ℂ).re

/-- Noncancellation of a translated logarithmic moment of the Euler coefficients.
The Dirichlet cutoff X can depend on the Taylor cutoff N. Both cutoffs must be
arbitrarily large, in the indicated order. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    ∀ p : Polynomial ℂ, p.eval 1 ≠ 0 →
    (∃ t : ℝ, 1 < t ∧ Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun z => p.eval z * E.LSeries z) 2 * (t : ℂ)^n)) →
    let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
    let u (k X : ℕ) := (-1 : ℂ)^k *
      ∑ d ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] a) 2 d
    let b (k X : ℕ) := ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * iteratedDeriv i (fun z => p.eval z) 2 * u (k-i) X
    ∃ j ≤ Module.finrank ℤ E.Point, ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ N : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
        ε ≤ ‖∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n‖

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H3 := by
  intro absconv noncancel K _ _ _ E _ L hL
  cases ho : meromorphicOrderAt L 1 with
  | top =>
    filter_upwards [real_approach.eventually (meromorphicOrderAt_eq_top_iff.mp ho)] with x hx
    simp [logDeriv_apply, hx]
    positivity
  | coe m =>
    apply upper_of_order_le (hL.1 1) ho
    by_cases hpos : 0 < m
    · let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
      have habs : LSeries.abscissaOfAbsConv a < (2 : ℂ).re := absconv K E
      have ha : AnalyticAt ℂ E.LSeries 2 := LSeries_analyticOnNhd a 2 habs
      have hEL : L =ᶠ[𝓝 2] E.LSeries := by
        filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds
          (show (2 : ℂ) ∈ {s : ℂ | 3/2 < s.re} by norm_num)] with s hs
        exact hL.2 s hs
      obtain ⟨p,F,hp,hF,hF2,hF1⟩ := clear_poles L hL.1 (ha.congr hEL.symm) m hpos ho
      have hR : (1 : ℝ) < 2 := by norm_num
      have hp2 : F =ᶠ[𝓝 2] fun z => p.eval z * E.LSeries z :=
        hF2.trans (Filter.EventuallyEq.rfl.mul hEL)
      have hseed : ¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ) := by
        intro hz
        have htop := meromorphicOrderAt_eq_top_iff.mpr
          ((hEL.trans hz).filter_mono nhdsWithin_le_nhds)
        exact (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp
          ⟨1, by rw [ho]; exact WithTop.coe_ne_top⟩) 2 htop
      obtain ⟨j,hjr,ε,hε,hw⟩ := noncancel K E ⟨L,hL⟩ hseed p hp
        ⟨3/2, by norm_num, sampled_series_summable hF hp2⟩
      let u (k X : ℕ) := (-1 : ℂ)^k *
        ∑ d ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] a) 2 d
      let b (k X : ℕ) := ∑ i ∈ Finset.range (k+1),
        (k.choose i : ℂ) * iteratedDeriv i (fun z => p.eval z) 2 * u (k-i) X
      have hu (k : ℕ) : Tendsto (u k) atTop (𝓝 (iteratedDeriv k E.LSeries 2)) := by
        change Tendsto _ _ (𝓝 (iteratedDeriv k (LSeries a) 2))
        rw [LSeries_iteratedDeriv k habs]
        have hsum : LSeriesSummable (LSeries.logMul^[k] a) 2 :=
          LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
            rwa [LSeries.absicssaOfAbsConv_logPowMul])
        exact hsum.LSeriesHasSum.tendsto_sum_nat.const_mul _
      have hb (k : ℕ) : Tendsto (b k) atTop (𝓝 (iteratedDeriv k F 2)) := by
        rw [hp2.iteratedDeriv_eq k, iteratedDeriv_fun_mul
          (p.differentiable.analyticAt (z := (2 : ℂ))).contDiffAt ha.contDiffAt]
        exact tendsto_finsetSum _ fun i _ => (hu (k-i)).const_mul _
      have hj := derivative_ne_zero_of_cutoffs hR hF b hb j hε hw
      have hFone : AnalyticAt ℂ F 1 := hF 1 (by
        norm_num [Metric.mem_ball, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num])
      have hsame : meromorphicOrderAt F 1 = (m : WithTop ℤ) := by
        have hg : AnalyticAt ℂ (fun z => p.eval z) 1 := p.differentiable.analyticAt 1
        exact (meromorphicOrderAt_congr hF1).trans
          ((meromorphicOrderAt_mul_of_ne_zero (f := L) hg hp).trans ho)
      exact (central_order_le hFone hsame hj).trans (by exact_mod_cast hjr)
    · exact (le_of_not_gt hpos).trans (Int.natCast_nonneg _)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3
