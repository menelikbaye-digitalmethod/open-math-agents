import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2
import Mathlib

/-!
A reduction through the exponent of the original point-count Euler products.
The arithmetic hypothesis uses all norm cutoffs. The analytic hypothesis
compares that exponent with the size of the continuation at dyadic distances
from the center. A local meromorphic factorization translates this size
estimate into an integer order of vanishing, also covering poles.

For partial Euler products at the central point see Keith Conrad,
Partial Euler Products on the Critical Line (2005), sections 3–5.
No asymptotic leading constant for these products is assumed.
-/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1


open NumberField IsDedekindDomain Filter Topology

/-- Prime ideals up to a given norm form a finite set. -/
theorem finite_primes_to (K : Type) [Field K] [NumberField K] (X : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | v.asIdeal.absNorm ≤ X}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le X).preimage fun _ _ _ _ h =>
    HeightOneSpectrum.ext h

private lemma dyadic_right :
    Tendsto (fun n : ℕ ↦ 1 + (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).const_add 1
  · change 1 < 1 + (1/2 : ℝ)^n
    exact lt_add_of_pos_right _ (by positivity)

private lemma dyadic_punctured :
    Tendsto (fun n : ℕ ↦ ((1 + (1 / 2 : ℝ) ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
  · simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.comp
      (dyadic_right.mono_right nhdsWithin_le_nhds)
  · change ((1 + (1 / 2 : ℝ) ^ n : ℝ) : ℂ) ≠ 1
    exact_mod_cast (show (1 + (1/2 : ℝ)^n) ≠ 1 by exact ne_of_gt (lt_add_of_pos_right _ (by positivity)))

private lemma order_ne_top_of_dyadic_nonzero {L : ℂ → ℂ}
    (h : ∃ᶠ n : ℕ in atTop, L ((1 + (1/2 : ℝ)^n : ℝ) : ℂ) ≠ 0) :
    meromorphicOrderAt L 1 ≠ ⊤ := by
  intro ht
  obtain ⟨n, hn, hz⟩ := (h.and_eventually (dyadic_punctured.eventually (meromorphicOrderAt_eq_top_iff.mp ht))).exists
  exact hn hz

private lemma dyadic_log_norm_order {L : ℂ → ℂ} {a : ℤ} (hm : MeromorphicAt L 1)
    (ha : meromorphicOrderAt L 1 = a) :
    Tendsto (fun n : ℕ ↦ Real.log ‖L ((1 + (1/2 : ℝ)^n : ℝ) : ℂ)‖ / (n * Real.log 2))
      atTop (𝓝 (-(a : ℝ))) := by
  let z (n : ℕ) : ℂ := ((1 + (1/2 : ℝ)^n : ℝ) : ℂ)
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_eq_int_iff hm).mp ha
  have hz : Tendsto z atTop (𝓝[≠] 1) := dyadic_punctured
  have hgz := hg.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ‖g (z n)‖) atTop (𝓝 (Real.log ‖g 1‖)) :=
    hgz.norm.log (norm_ne_zero_iff.mpr hne)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h2
  have hlim : Tendsto (fun n : ℕ ↦ -(a : ℝ) + Real.log ‖g (z n)‖ / (n * Real.log 2))
      atTop (𝓝 (-(a : ℝ))) := by
    simpa using (hlog.div_atTop hden).const_add (-(a : ℝ))
  apply hlim.congr'
  filter_upwards [hz.eventually hfac, hgz.eventually_ne hne, eventually_gt_atTop 0] with n hf hn hn₀
  change L (z n) = (z n - 1)^a * g (z n) at hf
  change _ = Real.log ‖L (z n)‖ / _
  have hd : z n - 1 = (((1/2 : ℝ)^n : ℝ) : ℂ) := by simp [z]
  have hp : 0 < (1/2 : ℝ)^n := by positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
  change g (z n) ≠ 0 at hn
  rw [hf, norm_mul, hd, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    Real.log_mul (zpow_ne_zero a hp.ne') (norm_ne_zero_iff.mpr hn), Real.log_zpow, Real.log_pow]
  simp only [one_div, Real.log_inv]
  field_simp [hn', h2.ne']

private lemma dyadic_log_order_witness {L : ℂ → ℂ} (hm : MeromorphicAt L 1)
    (hn : ∃ᶠ n : ℕ in atTop, L (1 + (1 / 2 : ℂ) ^ n) ≠ 0) :
    ∃ a : ℤ, meromorphicOrderAt L 1 = a ∧
      Tendsto (fun n : ℕ ↦ Real.log ‖L (1 + (1 / 2 : ℂ) ^ n)‖ / ((n : ℝ) * Real.log 2))
        atTop (𝓝 (-(a : ℝ))) := by
  have ht : meromorphicOrderAt L 1 ≠ ⊤ := order_ne_top_of_dyadic_nonzero (by simpa using hn)
  let a := (meromorphicOrderAt L 1).untop₀
  have ha : meromorphicOrderAt L 1 = a := (WithTop.coe_untop₀_of_ne_top ht).symm
  exact ⟨a, ha, by simpa using dyadic_log_norm_order hm ha⟩

namespace NumberFieldObservable

open Filter Topology

-- Residue and real-approach lemmas from @ijohanne’s reduction of number-field weak BSD.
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

-- uses note #511032
/-- Converse of `recover_order` in the reduction: a finite order `r` at `1` gives the observable. -/
theorem obs_of_order {L : ℂ → ℂ} (hm : MeromorphicAt L 1) (r : ℕ)
    (h : meromorphicOrderAt L 1 = r) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
  have hf : meromorphicOrderAt L 1 ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
  have hu : ((meromorphicOrderAt L 1).untop₀ : ℂ) = (r : ℂ) := by rw [h]; simp
  have ht := (log_derivative_residue L hm hf).comp real_approach
  rw [hu] at ht
  have hre : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
      (𝓝 (r : ℝ)) := by
    have h0 : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
        (𝓝 ((r : ℂ).re)) := (Complex.continuous_re.tendsto (r : ℂ)).comp ht
    rwa [Complex.natCast_re] at h0
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 1,
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
    filter_upwards [hre.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))]
      with x hx
    rw [Real.dist_eq] at hx
    exact hx.le
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 :=
    real_approach.eventually ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hf)
  exact (h2.and h1).frequently

end NumberFieldObservable

/-- The exponent in the original BSD product of local point-count ratios.
At a good prime of norm q, evaluating the Euler polynomial at 1/q gives
the number of points on the reduction divided by q. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
  let A := fun X : ℕ =>
    (∑ v ∈ (finite_primes_to K X).toFinset,
      Real.log (((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)).eval₂
        (Int.castRingHom ℝ) ((v.asIdeal.absNorm : ℝ)⁻¹))) / Real.log (Real.log X)
  Tendsto A atTop (𝓝 (Module.finrank ℤ E.Point : ℝ))

/-- Analytic transfer from the exponent of the finite Euler products to the
logarithmic size of a continuation on the real ray. Dyadic displacements at
1 give log displacement exactly -n log 2. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
  let A := fun X : ℕ =>
    (∑ v ∈ (finite_primes_to K X).toFinset,
      Real.log (((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)).eval₂
        (Int.castRingHom ℝ) ((v.asIdeal.absNorm : ℝ)⁻¹))) / Real.log (Real.log X)
  ∀ c : ℝ, Tendsto A atTop (𝓝 c) →
    (∃ᶠ n : ℕ in atTop, L (1 + (1 / 2 : ℂ) ^ n) ≠ 0) ∧
    Tendsto (fun n : ℕ => Real.log ‖L (1 + (1 / 2 : ℂ) ^ n)‖ / ((n : ℝ) * Real.log 2))
      atTop (𝓝 (-c))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H2 := by
  intro counts transfer K _ _ _ E _ L hL
  let r := Module.finrank ℤ E.Point
  obtain ⟨hnz, hlim⟩ := transfer K E L hL (r : ℝ) (counts K E)
  obtain ⟨a, ha, horder⟩ := dyadic_log_order_witness (hL.1 1) hnz
  have heq : (a : ℝ) = (r : ℝ) := neg_inj.mp (tendsto_nhds_unique horder hlim)
  have heq' : a = (r : ℤ) := by exact_mod_cast heq
  apply NumberFieldObservable.obs_of_order (hL.1 1) r
  simpa [heq'] using ha

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R1
