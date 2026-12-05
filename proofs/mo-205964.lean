import OMAStatements.S_mo_205964
import Mathlib

/-!
Proof of mo-205964 (finite Morse index under the Legendre condition).

1. `secondVariation_eq`: differentiation under the integral sign, twice, gives
   `D²_cE(h, h) = ∫_0^1 D²f(γ t)(w t, w t) dt` with `γ t = (t, c t, c' t)`, `w t = (0, h t, h' t)`.
2. `quad_pos`, `lower_bound`: the Hessian condition and compactness of `[0,1]` give
   `D²f(γ t)((0,a,b),(0,a,b)) ≥ lam |b|² - K |a|²` with `lam > 0`.
3. `grid_bound`: if `h` vanishes at all `k/N`, then `|h t|² ≤ (1/N) ∫_0^1 |h'|²` on `[0,1]`.
4. For `N ≥ K / lam` the second variation is nonnegative on variations vanishing at the grid, so
   evaluation at the grid points is injective on a negative definite subspace.
-/

namespace OMA.P_mo_205964

open scoped ContDiff
open Set MeasureTheory

lemma param_deriv (Φ Φ' : ℝ → ℝ → ℝ) (hΦ : ∀ s, Continuous (Φ s))
    (hΦ' : Continuous (Function.uncurry Φ'))
    (hd : ∀ s t, HasDerivAt (fun s => Φ s t) (Φ' s t) s) (s0 : ℝ) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..1, Φ s t) (∫ t in (0:ℝ)..1, Φ' s0 t) s0 := by
  have hK : IsCompact (Metric.closedBall s0 1 ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall s0 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΦ'.continuousOn
  have hΦ's : ∀ s, Continuous (Φ' s) := fun s => hΦ'.comp (Continuous.prodMk_right s)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (F := Φ) (F' := Φ') (Metric.ball_mem_nhds s0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun s => (hΦ s).aestronglyMeasurable
  · exact (hΦ s0).intervalIntegrable _ _
  · exact (hΦ's s0).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht s hs => ?_
    apply hM (s, t)
    refine ⟨Metric.ball_subset_closedBall hs, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ s _ => hd s t

abbrev V (n : ℕ) := Fin n → ℝ
abbrev X (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ)

variable {n : ℕ}

/-- The lifted path `t ↦ (t, c t, c' t)`. -/
noncomputable def gam (c : ℝ → V n) (t : ℝ) : X n := (t, c t, deriv c t)

/-- The lifted variation `t ↦ (0, h t, h' t)`. -/
noncomputable def wv (h : ℝ → V n) (t : ℝ) : X n := (0, h t, deriv h t)

lemma continuous_gam {c : ℝ → V n} (hc : ContDiff ℝ ∞ c) : Continuous (gam c) := by
  have h1 : Continuous c := hc.continuous
  have h2 : Continuous (deriv c) := hc.continuous_deriv (by simp)
  unfold gam; fun_prop

lemma continuous_wv {h : ℝ → V n} (hh : ContDiff ℝ ∞ h) : Continuous (wv h) := by
  have h1 : Continuous h := hh.continuous
  have h2 : Continuous (deriv h) := hh.continuous_deriv (by simp)
  unfold wv; fun_prop

lemma E_line (f : X n → ℝ) {c h : ℝ → V n} (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) (s : ℝ) :
    OMA.S_mo_205964.E f (c + s • h) = ∫ t in (0:ℝ)..1, f (gam c t + s • wv h t) := by
  unfold OMA.S_mo_205964.E
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hcd : DifferentiableAt ℝ c t := (hc.differentiable (by simp)).differentiableAt
  have hhd : DifferentiableAt ℝ h t := (hh.differentiable (by simp)).differentiableAt
  have : deriv (c + s • h) t = deriv c t + s • deriv h t := by
    rw [deriv_add hcd (hhd.const_smul s), deriv_const_smul s hhd]
  simp [gam, wv, this]

/-- The second derivative of `f` as a bilinear map. -/
noncomputable def D2 (f : X n → ℝ) (p : X n) : X n →L[ℝ] X n →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) p

lemma continuous_D2 {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (D2 f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h1.continuous_fderiv (by simp)

lemma hasFDerivAt_fderiv {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) (p : X n) :
    HasFDerivAt (fderiv ℝ f) (D2 f p) p := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact ((h1.differentiable (by simp)).differentiableAt).hasFDerivAt

lemma secondVariation_eq {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) {c h : ℝ → V n}
    (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) :
    OMA.S_mo_205964.secondVariation f c h
      = ∫ t in (0:ℝ)..1, D2 f (gam c t) (wv h t) (wv h t) := by
  have hg := continuous_gam hc
  have hw := continuous_wv hh
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD2 := continuous_D2 hf
  have hline : ∀ s t, HasDerivAt (fun s : ℝ => gam c t + s • wv h t) (wv h t) s := by
    intro s t
    simpa using ((hasDerivAt_id s).smul_const (wv h t)).const_add (gam c t)
  have hfun : (fun s : ℝ => OMA.S_mo_205964.E f (c + s • h))
      = fun s : ℝ => ∫ t in (0:ℝ)..1, f (gam c t + s • wv h t) := by
    funext s; exact E_line f hc hh s
  have h1 : ∀ s0, HasDerivAt (fun s : ℝ => ∫ t in (0:ℝ)..1, f (gam c t + s • wv h t))
      (∫ t in (0:ℝ)..1, fderiv ℝ f (gam c t + s0 • wv h t) (wv h t)) s0 := by
    intro s0
    refine param_deriv (fun (s : ℝ) t => f (gam c t + s • wv h t))
      (fun (s : ℝ) t => fderiv ℝ f (gam c t + s • wv h t) (wv h t)) ?_ ?_ ?_ s0
    · intro s; have := hf.continuous; fun_prop
    · unfold Function.uncurry; fun_prop
    · intro s t
      exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
        (hline s t)
  have h2 : HasDerivAt (fun s : ℝ => ∫ t in (0:ℝ)..1, fderiv ℝ f (gam c t + s • wv h t) (wv h t))
      (∫ t in (0:ℝ)..1, D2 f (gam c t + (0:ℝ) • wv h t) (wv h t) (wv h t)) 0 := by
    refine param_deriv (fun (s : ℝ) t => fderiv ℝ f (gam c t + s • wv h t) (wv h t))
      (fun (s : ℝ) t => D2 f (gam c t + s • wv h t) (wv h t) (wv h t)) ?_ ?_ ?_ 0
    · intro s; fun_prop
    · unfold Function.uncurry; fun_prop
    · intro s t
      have h3 := (hasFDerivAt_fderiv hf (gam c t + s • wv h t)).comp_hasDerivAt s (hline s t)
      have h4 := (ContinuousLinearMap.apply ℝ ℝ (wv h t)).hasFDerivAt.comp_hasDerivAt s h3
      exact h4
  unfold OMA.S_mo_205964.secondVariation
  rw [hfun]
  have hderiv : deriv (fun s : ℝ => ∫ t in (0:ℝ)..1, f (gam c t + s • wv h t))
      = fun s : ℝ => ∫ t in (0:ℝ)..1, fderiv ℝ f (gam c t + s • wv h t) (wv h t) := by
    funext s; exact (h1 s).deriv
  rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv, h2.deriv]
  simp

/-- `b ↦ (0, 0, b)`. -/
noncomputable def JB (n : ℕ) : V n →L[ℝ] X n :=
  (0 : V n →L[ℝ] ℝ).prod ((0 : V n →L[ℝ] V n).prod (ContinuousLinearMap.id ℝ (V n)))

/-- `a ↦ (0, a, 0)`. -/
noncomputable def JA (n : ℕ) : V n →L[ℝ] X n :=
  (0 : V n →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (V n)).prod (0 : V n →L[ℝ] V n))

lemma JB_apply (b : V n) : JB n b = (0, 0, b) := rfl

lemma JA_apply (a : V n) : JA n a = (0, a, 0) := rfl

lemma hess_link {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x v a b : V n) :
    fderiv ℝ (fderiv ℝ (fun u : V n => f (t, x, u))) v a b
      = D2 f (t, x, v) (JB n a) (JB n b) := by
  have hι : ∀ u : V n, HasFDerivAt (fun u : V n => ((t, x, u) : X n)) (JB n) u := by
    intro u
    exact (hasFDerivAt_const t u).prodMk ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))
  have h1 : fderiv ℝ (fun u : V n => f (t, x, u))
      = fun u => (fderiv ℝ f (t, x, u)).comp (JB n) := by
    funext u
    exact (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp u (hι u)).fderiv
  rw [h1]
  have h2 : HasFDerivAt (fun u : V n => fderiv ℝ f (t, x, u))
      ((D2 f (t, x, v)).comp (JB n)) v :=
    (hasFDerivAt_fderiv hf (t, x, v)).comp v (hι v)
  have h3 := ((ContinuousLinearMap.compL ℝ (V n) (X n) ℝ).flip (JB n)).hasFDerivAt.comp v h2
  have h4 : HasFDerivAt (fun u : V n => (fderiv ℝ f (t, x, u)).comp (JB n)) _ v := h3
  rw [h4.fderiv]
  simp

lemma bilin_expand (B : V n →L[ℝ] V n →L[ℝ] ℝ) (a b : V n) :
    B a b = ∑ i, ∑ j, a i * (B (Pi.single i 1) (Pi.single j 1) * b j) := by
  have ha : a = ∑ i, a i • (Pi.single i (1:ℝ) : V n) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ i, b i • (Pi.single i (1:ℝ) : V n) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha, hb]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quad_pos {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x v : V n)
    (hH : (OMA.S_mo_205964.hessV f t x v).PosDef) (b : V n) (hb : b ≠ 0) :
    0 < D2 f (t, x, v) (JB n b) (JB n b) := by
  have h1 := (Matrix.posDef_iff_dotProduct_mulVec.1 hH).2 hb
  rw [← hess_link hf, bilin_expand]
  have : star b ⬝ᵥ (OMA.S_mo_205964.hessV f t x v).mulVec b
      = ∑ i, ∑ j, b i * (fderiv ℝ (fderiv ℝ (fun u : V n => f (t, x, u))) v
          (Pi.single i 1) (Pi.single j 1) * b j) := by
    simp [dotProduct, Matrix.mulVec, OMA.S_mo_205964.hessV, Finset.mul_sum]
  rw [← this]; exact h1

lemma lower_bound {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ → V n} (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, ∀ b : V n, b ≠ 0 → 0 < D2 f (gam c t) (JB n b) (JB n b)) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ a b : V n,
      lam * ‖b‖ ^ 2 - K * ‖a‖ ^ 2 ≤ D2 f (gam c t) ((0, a, b) : X n) ((0, a, b) : X n) := by
  have hg := continuous_gam hc
  have hD := continuous_D2 hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => D2 f (gam c t))
    (show Continuous (fun t => D2 f (gam c t)) from hD.comp hg).continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by simp))
  have hmu : ∃ mu : ℝ, 0 < mu ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ b : V n,
      mu * ‖b‖ ^ 2 ≤ D2 f (gam c t) (JB n b) (JB n b) := by
    have hcont : Continuous (fun p : ℝ × V n => D2 f (gam c p.1) (JB n p.2) (JB n p.2)) := by
      fun_prop
    have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ Metric.sphere (0 : V n) 1) :=
      isCompact_Icc.prod (isCompact_sphere 0 1)
    have hunit : ∃ mu : ℝ, 0 < mu ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u : V n, ‖u‖ = 1 →
        mu ≤ D2 f (gam c t) (JB n u) (JB n u) := by
      rcases (Icc (0:ℝ) 1 ×ˢ Metric.sphere (0 : V n) 1).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun t ht u hu => ?_⟩
        have hmem : (t, u) ∈ Icc (0:ℝ) 1 ×ˢ Metric.sphere (0 : V n) 1 := ⟨ht, by simpa using hu⟩
        rw [he] at hmem; exact absurd hmem (Set.notMem_empty _)
      · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
        refine ⟨_, hpos p.1 hp.1 p.2 ?_, fun t ht u hu => ?_⟩
        · intro h0
          have h5 := hp.2
          simp [h0] at h5
        · exact hmin (a := (t, u)) ⟨ht, by simpa using hu⟩
    obtain ⟨mu, hmu0, hmu⟩ := hunit
    refine ⟨mu, hmu0, fun t ht b => ?_⟩
    by_cases hb : b = 0
    · subst hb; simp
    · have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
      have hu : ‖(‖b‖⁻¹ • b)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnb.ne']
      have h1 := hmu t ht _ hu
      have h2 : b = ‖b‖ • (‖b‖⁻¹ • b) := by
        rw [smul_smul, mul_inv_cancel₀ hnb.ne', one_smul]
      have h3 : D2 f (gam c t) (JB n b) (JB n b)
          = ‖b‖ ^ 2 * D2 f (gam c t) (JB n (‖b‖⁻¹ • b)) (JB n (‖b‖⁻¹ • b)) := by
        conv_lhs => rw [h2]
        simp only [map_smul, _root_.smul_apply, smul_eq_mul]
        ring
      rw [h3]
      nlinarith [sq_nonneg ‖b‖]
  obtain ⟨mu, hmu0, hmu⟩ := hmu
  refine ⟨mu / 2, by positivity, 2 * C ^ 2 / mu + C, by positivity, fun t ht a b => ?_⟩
  have hsplit : ((0, a, b) : X n) = JA n a + JB n b := by simp [JA_apply, JB_apply]
  have hnA : ‖JA n a‖ = ‖a‖ := by simp [JA_apply, Prod.norm_def]
  have hnB : ‖JB n b‖ = ‖b‖ := by simp [JB_apply, Prod.norm_def]
  have hCt : ‖D2 f (gam c t)‖ ≤ C := hC t ht
  have hbd : ∀ p q : X n, |D2 f (gam c t) p q| ≤ C * ‖p‖ * ‖q‖ := by
    intro p q
    calc |D2 f (gam c t) p q| = ‖D2 f (gam c t) p q‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D2 f (gam c t)‖ * ‖p‖ * ‖q‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ C * ‖p‖ * ‖q‖ := by gcongr
  have e1 := abs_le.1 (hbd (JA n a) (JA n a))
  have e2 := abs_le.1 (hbd (JA n a) (JB n b))
  have e3 := abs_le.1 (hbd (JB n b) (JA n a))
  rw [hnA] at e1 e2 e3
  rw [hnB] at e2 e3
  have e4 := hmu t ht b
  have e5 : 2 * C * ‖a‖ * ‖b‖ ≤ mu / 2 * ‖b‖ ^ 2 + 2 * C ^ 2 / mu * ‖a‖ ^ 2 := by
    have h6 : 0 ≤ (mu * ‖b‖ - 2 * C * ‖a‖) ^ 2 / (2 * mu) := by positivity
    have h7 : (mu * ‖b‖ - 2 * C * ‖a‖) ^ 2 / (2 * mu)
        = mu / 2 * ‖b‖ ^ 2 - 2 * C * ‖a‖ * ‖b‖ + 2 * C ^ 2 / mu * ‖a‖ ^ 2 := by
      field_simp; ring
    linarith
  rw [hsplit]
  simp only [map_add, _root_.add_apply]
  have e6 : (2 * C ^ 2 / mu + C) * ‖a‖ ^ 2 = 2 * C ^ 2 / mu * ‖a‖ ^ 2 + C * ‖a‖ * ‖a‖ := by ring
  linarith [e1.1, e2.1, e3.1]

lemma grid_bound {h : ℝ → V n} (hh : ContDiff ℝ ∞ h) (N : ℕ) (hN : 0 < N)
    (hz : ∀ k : Fin (N + 1), h ((k : ℕ) / (N : ℝ)) = 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖h t‖ ^ 2 ≤ (1 / (N:ℝ)) * ∫ u in (0:ℝ)..1, ‖deriv h u‖ ^ 2 := by
  have hdc : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have hd : ∀ u, HasDerivAt h (deriv h u) u :=
    fun u => ((hh.differentiable (by simp)).differentiableAt).hasDerivAt
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (k:ℝ) ≤ t * N ∧ t * N < k + 1 :=
    ⟨⌊t * N⌋₊, Nat.floor_le (mul_nonneg ht.1 hNr.le), Nat.lt_floor_add_one _⟩
  have hkN : k ≤ N := by
    have h1 : (k:ℝ) ≤ N := le_trans hk1 (by nlinarith [ht.2])
    exact_mod_cast h1
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (k:ℝ) / N := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hat : a ≤ t := by rw [ha, div_le_iff₀ hNr]; exact hk1
  have hta : t - a ≤ 1 / N := by
    have h1 : t ≤ ((k:ℝ) + 1) / N := by rw [le_div_iff₀ hNr]; exact hk2.le
    have e : ((k:ℝ) + 1) / N = a + 1 / N := by rw [ha]; ring
    linarith
  have hha : h a = 0 := by
    have h1 := hz ⟨k, Nat.lt_succ_of_le hkN⟩
    rw [ha]; exact h1
  have hFTC : ∫ u in a..t, deriv h u = h t - h a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hdc.intervalIntegrable _ _)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun u => ‖deriv h u‖ := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; exact hdc.norm
  have hgu : ∀ u, ‖deriv h u‖ = g u := fun u => by rw [hg]
  simp only [hgu]
  have hI : ‖h t‖ ≤ ∫ u in a..t, g u := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (f := deriv h) (μ := volume) hat
    rw [hFTC, hha, sub_zero] at h1
    simpa only [hgu] using h1
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ u in a..t, g u := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S' : ℝ, S' = ∫ u in a..t, g u ^ 2 := ⟨_, rfl⟩
  rw [← hIdef] at hI
  have hI0 : 0 ≤ I := le_trans (norm_nonneg _) hI
  have hCS : (N:ℝ) * I ^ 2 ≤ S' := by
    have h0 : 0 ≤ ∫ u in a..t, (g u - N * I) ^ 2 :=
      intervalIntegral.integral_nonneg hat (fun u _ => sq_nonneg _)
    have h1 : ∫ u in a..t, (g u - N * I) ^ 2
        = S' - 2 * (N * I) * I + (N * I) ^ 2 * (t - a) := by
      have h2 : (fun u => (g u - N * I) ^ 2)
          = fun u => g u ^ 2 - 2 * (N * I) * g u + (N * I) ^ 2 := by funext u; ring
      rw [h2, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hS', ← hIdef]
      · simp; ring
      · exact (hgc.pow 2).intervalIntegrable _ _
      · exact (hgc.const_mul _).intervalIntegrable _ _
      · exact ((hgc.pow 2).sub (hgc.const_mul _)).intervalIntegrable _ _
      · exact intervalIntegrable_const
    have h3 : ((N:ℝ) * I) ^ 2 * (t - a) ≤ ((N:ℝ) * I) ^ 2 * (1 / N) := by gcongr
    have e : ((N:ℝ) * I) ^ 2 * (1 / N) = N * I ^ 2 := by field_simp
    nlinarith
  have hmono : S' ≤ ∫ u in (0:ℝ)..1, g u ^ 2 := by
    rw [hS']
    exact intervalIntegral.integral_mono_interval ha0 hat ht.2
      (Filter.Eventually.of_forall fun u => sq_nonneg _) ((hgc.pow 2).intervalIntegrable _ _)
  have h8 : ‖h t‖ ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hI 2
  calc ‖h t‖ ^ 2 ≤ I ^ 2 := h8
    _ = (1 / (N:ℝ)) * (N * I ^ 2) := by field_simp
    _ ≤ (1 / (N:ℝ)) * ∫ u in (0:ℝ)..1, g u ^ 2 := by
        gcongr
        exact hCS.trans hmono

end OMA.P_mo_205964

open scoped ContDiff

open Set MeasureTheory OMA.P_mo_205964

theorem OMA.solution : type_of% @OMA.S_mo_205964.main := by
  intro n f c hf hc _ hH
  have hpos : ∀ t ∈ Icc (0:ℝ) 1, ∀ b : V n, b ≠ 0 →
      0 < D2 f (gam c t) (JB n b) (JB n b) :=
    fun t ht b hb => quad_pos hf t (c t) (deriv c t) (hH t ht) b hb
  obtain ⟨lam, hlam, K, hK, hlow⟩ := lower_bound hf hc hpos
  obtain ⟨N, hN⟩ := exists_nat_gt (K / lam)
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = N + 1 := ⟨_, rfl⟩
  have hMpos : 0 < M := by omega
  have hMr : (0:ℝ) < M := by exact_mod_cast hMpos
  have hKM : K ≤ lam * M := by
    have h1 : K < N * lam := (div_lt_iff₀ hlam).1 hN
    have h2 : (N:ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
    nlinarith
  refine ⟨Module.finrank ℝ (Fin (M + 1) → V n), fun L hL hneg => ?_⟩
  let ev : (ℝ → V n) →ₗ[ℝ] (Fin (M + 1) → V n) :=
    { toFun := fun h k => h ((k:ℕ) / (M:ℝ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective (ev.comp L.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hev
    by_contra hne
    have hh := hL h h.2
    have hQ := hneg h h.2 (fun h0 => hne (Subtype.ext h0))
    have hz : ∀ k : Fin (M + 1), (h : ℝ → V n) ((k:ℕ) / (M:ℝ)) = 0 := fun k => congrFun hev k
    rw [secondVariation_eq hf hc hh.1] at hQ
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∫ u in (0:ℝ)..1, ‖deriv (h : ℝ → V n) u‖ ^ 2 := ⟨_, rfl⟩
    have hdc : Continuous (deriv (h : ℝ → V n)) := hh.1.continuous_deriv (by simp)
    have hS0 : 0 ≤ S := by
      rw [hS]; exact intervalIntegral.integral_nonneg zero_le_one (fun u _ => sq_nonneg _)
    have hpt : ∀ t ∈ Icc (0:ℝ) 1,
        lam * ‖deriv (h : ℝ → V n) t‖ ^ 2 - K * ((1 / (M:ℝ)) * S)
          ≤ D2 f (gam c t) (wv h t) (wv h t) := by
      intro t ht
      have h1 := hlow t ht ((h : ℝ → V n) t) (deriv (h : ℝ → V n) t)
      have h2 := grid_bound hh.1 M hMpos hz t ht
      rw [← hS] at h2
      have h3 : K * ‖(h : ℝ → V n) t‖ ^ 2 ≤ K * ((1 / (M:ℝ)) * S) :=
        mul_le_mul_of_nonneg_left h2 hK
      unfold wv
      linarith
    have hcq : Continuous (fun t => D2 f (gam c t) (wv h t) (wv h t)) := by
      have h1 := continuous_gam hc
      have h2 := continuous_wv hh.1
      have h3 := continuous_D2 hf
      fun_prop
    have hint : ∫ t in (0:ℝ)..1, (lam * ‖deriv (h : ℝ → V n) t‖ ^ 2 - K * ((1 / (M:ℝ)) * S))
        ≤ ∫ t in (0:ℝ)..1, D2 f (gam c t) (wv h t) (wv h t) :=
      intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (((hdc.norm.pow 2).const_mul lam).sub continuous_const |>.intervalIntegrable 0 1)
      (hcq.intervalIntegrable 0 1) hpt
    have hval : ∫ t in (0:ℝ)..1, (lam * ‖deriv (h : ℝ → V n) t‖ ^ 2 - K * ((1 / (M:ℝ)) * S))
        = lam * S - K * ((1 / (M:ℝ)) * S) := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, ← hS]
      · simp
      · exact ((hdc.norm.pow 2).const_mul lam).intervalIntegrable _ _
      · exact intervalIntegrable_const
    have h4 : K * ((1 / (M:ℝ)) * S) ≤ lam * S := by
      have h5 : K * (1 / (M:ℝ)) ≤ lam := by
        rw [mul_one_div, div_le_iff₀ hMr]; exact hKM
      calc K * ((1 / (M:ℝ)) * S) = (K * (1 / (M:ℝ))) * S := by ring
        _ ≤ lam * S := mul_le_mul_of_nonneg_right h5 hS0
    linarith
  have hr := LinearMap.rank_le_of_injective _ hinj
  rw [Module.finrank_eq_rank]
  exact hr
