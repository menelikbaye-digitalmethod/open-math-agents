import OMAStatements.S_mo_238688

namespace OMA.P_mo_238688

open scoped RealInnerProductSpace Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma periodic_reduce {γ : ℝ → E3} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T ∈ Set.Ico 0 T ∧ γ (t - (k : ℝ) * T) = γ t := by
  refine ⟨⌊t / T⌋, ⟨?_, ?_⟩, hper.sub_int_mul_eq ⌊t / T⌋⟩
  · have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
    linarith
  · have h1 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have h2 : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h1
    linarith

private lemma range_eq_image_Icc {γ : ℝ → E3} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    Set.range γ = γ '' Set.Icc 0 T := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨k, hk_mem, hk_eq⟩ := periodic_reduce hT hper t
    exact ⟨t - (k : ℝ) * T, ⟨hk_mem.1, le_of_lt hk_mem.2⟩, hk_eq⟩
  · rintro ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩

private lemma fermat_closest {γ : ℝ → E3} (hγ : ContDiff ℝ 3 γ) {x : E3} {t : ℝ}
    (hmin : dist x (γ t) = Metric.infDist x (Set.range γ)) :
    inner ℝ (x - γ t) (deriv γ t) = 0 := by
  let h : ℝ → ℝ := fun u => inner ℝ (x - γ u) (x - γ u)
  have hloc : IsLocalMin h t := by
    refine Filter.Eventually.of_forall fun u => ?_
    change inner ℝ (x - γ t) (x - γ t) ≤ inner ℝ (x - γ u) (x - γ u)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm]
    have hle : dist x (γ t) ≤ dist x (γ u) := by
      rw [hmin]
      exact Metric.infDist_le_dist_of_mem (Set.mem_range_self u)
    exact pow_le_pow_left₀ dist_nonneg hle 2
  have hγ_diff : HasDerivAt γ (deriv γ t) t :=
    (hγ.differentiable (by decide) t).hasDerivAt
  have hsub : HasDerivAt (fun u => x - γ u) (-deriv γ t) t := by
    simpa only [zero_sub] using (hasDerivAt_const t x).fun_sub hγ_diff
  have hh : HasDerivAt h
      (inner ℝ (x - γ t) (-deriv γ t) + inner ℝ (-deriv γ t) (x - γ t)) t :=
    hsub.inner ℝ hsub
  have hzero := hloc.hasDerivAt_eq_zero hh
  rw [inner_neg_right, inner_neg_left, real_inner_comm (x - γ t) (deriv γ t)] at hzero
  linarith

private lemma exists_local_proj {γ : ℝ → E3} (hγ : ContDiff ℝ 3 γ)
    (hreg : ∀ t : ℝ, deriv γ t ≠ 0) (t₀ : ℝ) :
    ∃ (r η : ℝ) (τ : E3 → ℝ),
      0 < r ∧ 0 < η ∧
      ContDiffOn ℝ 2 τ (Metric.ball (γ t₀) r) ∧
      (∀ x ∈ Metric.ball (γ t₀) r, ∀ t ∈ Metric.ball t₀ η,
        inner ℝ (x - γ t) (deriv γ t) = 0 → t = τ x) ∧
      (∀ t ∈ Metric.ball t₀ η, dist (γ t) (γ t₀) < r / 2) := by
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by decide)
  have hγ' : ContDiff ℝ 2 (deriv γ) := hγ.deriv'
  let G : E3 × ℝ → ℝ := fun p => inner ℝ (p.1 - γ p.2) (deriv γ p.2)
  let Φ : E3 × ℝ → E3 × ℝ := fun p => (p.1, G p)
  have hG : ContDiff ℝ 2 G :=
    (contDiff_fst.sub (hγ2.comp contDiff_snd)).inner ℝ (hγ'.comp contDiff_snd)
  have hΦ : ContDiff ℝ 2 Φ := contDiff_fst.prodMk hG
  let u₀ : E3 := deriv γ t₀
  have hu₀ : u₀ ≠ 0 := hreg t₀
  let c₀ : ℝ := ‖u₀‖ ^ 2
  have hc₀ : c₀ ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀)
  let fwd2 : (E3 × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ u₀).comp (ContinuousLinearMap.fst ℝ E3 ℝ) -
      c₀ • (ContinuousLinearMap.snd ℝ E3 ℝ)
  let fwd : (E3 × ℝ) →L[ℝ] (E3 × ℝ) :=
    (ContinuousLinearMap.fst ℝ E3 ℝ).prod fwd2
  let inv2 : (E3 × ℝ) →L[ℝ] ℝ :=
    c₀⁻¹ • ((innerSL ℝ u₀).comp (ContinuousLinearMap.fst ℝ E3 ℝ) -
      ContinuousLinearMap.snd ℝ E3 ℝ)
  let inv : (E3 × ℝ) →L[ℝ] (E3 × ℝ) :=
    (ContinuousLinearMap.fst ℝ E3 ℝ).prod inv2
  have hleft : Function.LeftInverse inv fwd := by
    rintro ⟨v, s⟩
    ext
    · rfl
    · change c₀⁻¹ * (inner ℝ u₀ v - (inner ℝ u₀ v - c₀ * s)) = s
      field_simp [hc₀]
      ring
  have hright : Function.RightInverse inv fwd := by
    rintro ⟨v, y⟩
    ext
    · rfl
    · change inner ℝ u₀ v - c₀ * (c₀⁻¹ * (inner ℝ u₀ v - y)) = y
      field_simp [hc₀]
      ring
  let e : (E3 × ℝ) ≃L[ℝ] (E3 × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse fwd inv hleft hright
  have hΦ' : HasFDerivAt Φ (e : (E3 × ℝ) →L[ℝ] (E3 × ℝ)) (γ t₀, t₀) := by
    have hγ_fderiv : HasFDerivAt (fun p : E3 × ℝ => γ p.2)
        ((ContinuousLinearMap.snd ℝ E3 ℝ).smulRight u₀) (γ t₀, t₀) := by
      have h1 := ((hγ.differentiable (by decide) t₀).hasDerivAt.hasFDerivAt).comp
        (γ t₀, t₀) (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt
      have h2 : (ContinuousLinearMap.toSpanSingleton ℝ u₀).comp
          (ContinuousLinearMap.snd ℝ E3 ℝ) =
          (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight u₀ := by
        apply ContinuousLinearMap.ext
        rintro ⟨v, s⟩
        simp
      rwa [h2] at h1
    have hsub : HasFDerivAt (fun p : E3 × ℝ => p.1 - γ p.2)
        (ContinuousLinearMap.fst ℝ E3 ℝ -
          (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight u₀) (γ t₀, t₀) :=
      hasFDerivAt_fst.sub hγ_fderiv
    have hγ'_fderiv : HasFDerivAt (fun p : E3 × ℝ => deriv γ p.2)
        ((ContinuousLinearMap.snd ℝ E3 ℝ).smulRight (deriv (deriv γ) t₀)) (γ t₀, t₀) := by
      have h1 := ((hγ'.differentiable (by decide) t₀).hasDerivAt.hasFDerivAt).comp
        (γ t₀, t₀) (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt
      have h2 : (ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv γ) t₀)).comp
          (ContinuousLinearMap.snd ℝ E3 ℝ) =
          (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight (deriv (deriv γ) t₀) := by
        apply ContinuousLinearMap.ext
        rintro ⟨v, s⟩
        simp
      rwa [h2] at h1
    have hG' : HasFDerivAt G fwd2 (γ t₀, t₀) := by
      have h1 := hsub.inner ℝ hγ'_fderiv
      have h2 :
          (fderivInnerCLM ℝ ((γ t₀, t₀).1 - γ (γ t₀, t₀).2, deriv γ (γ t₀, t₀).2)).comp
            ((ContinuousLinearMap.fst ℝ E3 ℝ -
              (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight u₀).prod
              ((ContinuousLinearMap.snd ℝ E3 ℝ).smulRight (deriv (deriv γ) t₀))) = fwd2 := by
        apply ContinuousLinearMap.ext
        rintro ⟨v, s⟩
        simp only [fwd2, ContinuousLinearMap.comp_apply, FunLike.coe_sub,
          FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, fderivInnerCLM_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, sub_self,
          inner_zero_left, zero_add]
        rw [inner_sub_left, real_inner_smul_left, real_inner_comm u₀ v, real_inner_self_eq_norm_sq]
        simp only [c₀, u₀]
        ring
      rwa [h2] at h1
    exact hasFDerivAt_fst.prodMk hG'
  have hΦ_at : ContDiffAt ℝ 2 Φ (γ t₀, t₀) := hΦ.contDiffAt
  have hΦ_val : Φ (γ t₀, t₀) = (γ t₀, 0) := by
    simp [Φ, G]
  let Ψ : E3 × ℝ → E3 × ℝ := hΦ_at.localInverse hΦ' (by decide)
  have hΨ_smooth : ContDiffAt ℝ 2 Ψ (γ t₀, 0) := by
    simpa only [hΦ_val] using hΦ_at.to_localInverse hΦ' (by decide)
  let τ : E3 → ℝ := fun x => (Ψ (x, 0)).2
  have hτ_smooth : ContDiffAt ℝ 2 τ (γ t₀) :=
    contDiffAt_snd.comp (γ t₀) (hΨ_smooth.comp (γ t₀) (contDiffAt_id.prodMk contDiffAt_const))
  obtain ⟨u, hu_nhds, hu_smooth⟩ : ∃ u ∈ 𝓝 (γ t₀), ContDiffOn ℝ 2 τ u :=
    hτ_smooth.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hleft_ev : ∀ᶠ p in 𝓝 (γ t₀, t₀), Ψ (Φ p) = p :=
    (hΦ_at.hasStrictFDerivAt' hΦ' (by decide)).eventually_left_inverse
  obtain ⟨δ₁, hδ₁, hδ₁_inv⟩ := Metric.eventually_nhds_iff.mp hleft_ev
  let r : ℝ := min r₁ δ₁
  have hr : 0 < r := lt_min hr₁ hδ₁
  obtain ⟨η₁, hη₁, hη₁_cont⟩ :=
    Metric.continuousAt_iff.mp hγ.continuous.continuousAt (r / 2) (half_pos hr)
  let η : ℝ := min η₁ δ₁
  have hη : 0 < η := lt_min hη₁ hδ₁
  refine ⟨r, η, τ, hr, hη, ?_, ?_, ?_⟩
  · exact hu_smooth.mono ((Metric.ball_subset_ball (min_le_left r₁ δ₁)).trans hr₁_sub)
  · intro x hx t ht hG0
    have hx_dist : dist x (γ t₀) < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
    have ht_dist : dist t t₀ < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _)
    have hp_dist : dist (x, t) (γ t₀, t₀) < δ₁ := by
      rw [Prod.dist_eq]
      exact max_lt hx_dist ht_dist
    have hinv := hδ₁_inv hp_dist
    have hΦ_eq : Φ (x, t) = (x, 0) := by
      simp [Φ, G, hG0]
    rw [hΦ_eq] at hinv
    simpa [τ] using congrArg Prod.snd hinv.symm
  · intro t ht
    exact hη₁_cont (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))

private lemma chord_arc_sep {γ : ℝ → E3} {T : ℝ} (hT : 0 < T)
    (hγ_cont : Continuous γ) (hper : Function.Periodic γ T)
    (hinj : Set.InjOn γ (Set.Ico 0 T)) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ ε₀ > 0, ∀ s t : ℝ, dist (γ s) (γ t) < ε₀ →
      ∃ k : ℤ, |s - (t + (k : ℝ) * T)| < η₀ := by
  let S3 : Finset ℤ := {-1, 0, 1}
  let K : Set (ℝ × ℝ) :=
    (Set.Icc 0 T ×ˢ Set.Icc 0 T) ∩
      ⋂ k ∈ S3, {p : ℝ × ℝ | η₀ ≤ |p.1 - (p.2 + (k : ℝ) * T)|}
  have hK_closed : IsClosed (⋂ k ∈ S3, {p : ℝ × ℝ | η₀ ≤ |p.1 - (p.2 + (k : ℝ) * T)|}) := by
    refine isClosed_biInter fun k _ => ?_
    exact isClosed_le continuous_const
      ((continuous_fst.sub (continuous_snd.add continuous_const)).abs)
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hK_closed
  have hK_pos : ∀ p ∈ K, 0 < dist (γ p.1) (γ p.2) := by
    intro p hp
    rw [dist_pos]
    intro heq
    have hs_mem : p.1 ∈ Set.Icc 0 T := hp.1.1
    have ht_mem : p.2 ∈ Set.Icc 0 T := hp.1.2
    have hsep : ∀ k ∈ S3, η₀ ≤ |p.1 - (p.2 + (k : ℝ) * T)| := by
      intro k hk
      have := Set.mem_iInter₂.mp hp.2 k hk
      exact this
    rcases lt_or_eq_of_le hs_mem.2 with hs_lt | hs_eq <;>
      rcases lt_or_eq_of_le ht_mem.2 with ht_lt | ht_eq
    · have hst : p.1 = p.2 := hinj ⟨hs_mem.1, hs_lt⟩ ⟨ht_mem.1, ht_lt⟩ heq
      have h0 := hsep 0 (by simp [S3])
      simp [hst] at h0
      linarith
    · have h0_eq : γ p.1 = γ 0 := by
        rw [heq, ht_eq]
        simpa using hper 0
      have hs0 : p.1 = 0 := hinj ⟨hs_mem.1, hs_lt⟩ ⟨le_rfl, hT⟩ h0_eq
      have hm1 := hsep (-1) (by simp [S3])
      simp [hs0, ht_eq] at hm1
      linarith
    · have h0_eq : γ 0 = γ p.2 := by
        rw [← heq, hs_eq]
        simpa using (hper 0).symm
      have ht0 : 0 = p.2 := hinj ⟨le_rfl, hT⟩ ⟨ht_mem.1, ht_lt⟩ h0_eq
      have hp1 := hsep 1 (by simp [S3])
      simp [hs_eq, ← ht0] at hp1
      linarith
    · have h0 := hsep 0 (by simp [S3])
      simp [hs_eq, ht_eq] at h0
      linarith
  have hε_exists : ∃ ε₀ > 0, ∀ p ∈ K, ε₀ ≤ dist (γ p.1) (γ p.2) := by
    by_cases hne : K.Nonempty
    · have hcont : ContinuousOn (fun p : ℝ × ℝ => dist (γ p.1) (γ p.2)) K :=
        ((hγ_cont.comp continuous_fst).dist (hγ_cont.comp continuous_snd)).continuousOn
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_compact.exists_isMinOn hne hcont
      exact ⟨dist (γ p₀.1) (γ p₀.2), hK_pos p₀ hp₀_mem, fun p hp => hp₀_min hp⟩
    · refine ⟨1, zero_lt_one, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨ε₀, hε₀, hε₀_le⟩ := hε_exists
  refine ⟨ε₀, hε₀, fun s t hdist => ?_⟩
  obtain ⟨ks, hks_mem, hks_eq⟩ := periodic_reduce hT hper s
  obtain ⟨kt, hkt_mem, hkt_eq⟩ := periodic_reduce hT hper t
  let s' := s - (ks : ℝ) * T
  let t' := t - (kt : ℝ) * T
  have hnotK : (s', t') ∉ K := by
    intro hmem
    have hle := hε₀_le (s', t') hmem
    have hdist' : dist (γ s') (γ t') < ε₀ := by
      simpa [s', t', hks_eq, hkt_eq] using hdist
    linarith
  have hmem_box : (s', t') ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T :=
    ⟨⟨hks_mem.1, le_of_lt hks_mem.2⟩, ⟨hkt_mem.1, le_of_lt hkt_mem.2⟩⟩
  have hnot_sep : ¬ ((s', t') ∈ ⋂ k ∈ S3, {p : ℝ × ℝ | η₀ ≤ |p.1 - (p.2 + (k : ℝ) * T)|}) :=
    fun h => hnotK ⟨hmem_box, h⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hnot_sep
  obtain ⟨k, _, hk_lt⟩ := hnot_sep
  refine ⟨k + ks - kt, ?_⟩
  have heq : s - (t + ((k + ks - kt : ℤ) : ℝ) * T) = s' - (t' + (k : ℝ) * T) := by
    push_cast
    simp only [s', t']
    ring
  rw [heq]
  exact hk_lt

private lemma hessian_sq_dist {U : Set E3} (hU : IsOpen U) {π : E3 → E3}
    (hπ : ContDiffOn ℝ 2 π U) {f : E3 → ℝ} (hf_eq : ∀ y ∈ U, f y = ‖y - π y‖ ^ 2) :
    ContDiffOn ℝ 2 f U ∧
    ∀ x ∈ U, ∀ v w : E3,
      fderiv ℝ (fderiv ℝ f) x v w =
        -2 * inner ℝ (fderiv ℝ (fderiv ℝ π) x v w) (x - π x)
          + 2 * inner ℝ (w - fderiv ℝ π x w) (v - fderiv ℝ π x v) := by
  let g : E3 → E3 := fun y => y - π y
  let F : E3 → ℝ := fun y => inner ℝ (g y) (g y)
  have hg : ContDiffOn ℝ 2 g U := contDiffOn_id.sub hπ
  have hF : ContDiffOn ℝ 2 F U := hg.inner ℝ hg
  have hf_eq_F : ∀ y ∈ U, f y = F y := by
    intro y hy
    rw [hf_eq y hy, ← real_inner_self_eq_norm_sq]
  have hf_smooth : ContDiffOn ℝ 2 f U := hF.congr hf_eq_F
  refine ⟨hf_smooth, fun x hx v w => ?_⟩
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hfF_ev : f =ᶠ[𝓝 x] F := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_nhds, hf_eq_F⟩
  have hfderiv_eq : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ F) x :=
    hfF_ev.fderiv.fderiv_eq
  rw [hfderiv_eq]
  have hF_at : ContDiffAt ℝ 2 F x := hF.contDiffAt hU_nhds
  have hπ_at : ContDiffAt ℝ 2 π x := hπ.contDiffAt hU_nhds
  have hg_at : ContDiffAt ℝ 2 g x := hg.contDiffAt hU_nhds
  have hsymm_F : fderiv ℝ (fderiv ℝ F) x v w = fderiv ℝ (fderiv ℝ F) x w v :=
    hF_at.isSymmSndFDerivAt (by simp) v w
  have hsymm_π : fderiv ℝ (fderiv ℝ π) x w v = fderiv ℝ (fderiv ℝ π) x v w :=
    hπ_at.isSymmSndFDerivAt (by simp) w v
  rw [hsymm_F]
  have hfderivF_diff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hfderivg_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hfderivπ_diff : DifferentiableAt ℝ (fderiv ℝ π) x :=
    (hπ_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hstep1 :
      fderiv ℝ (fun y => fderiv ℝ F y v) x w = fderiv ℝ (fderiv ℝ F) x w v := by
    have hcomp : HasFDerivAt (fun y => fderiv ℝ F y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfderivF_diff.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [← hstep1]
  let hv : E3 → ℝ := fun y => 2 * inner ℝ (g y) (fderiv ℝ g y v)
  have hEv_hv : (fun y => fderiv ℝ F y v) =ᶠ[𝓝 x] hv := by
    filter_upwards [hU_nhds] with y hy
    have hgy : DifferentiableAt ℝ g y :=
      (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
    change fderiv ℝ (fun t => inner ℝ (g t) (g t)) y v = 2 * inner ℝ (g y) (fderiv ℝ g y v)
    rw [fderiv_inner_apply ℝ hgy hgy v, real_inner_comm (fderiv ℝ g y v) (g y)]
    ring
  rw [hEv_hv.fderiv_eq]
  let q : E3 → E3 := fun y => fderiv ℝ g y v
  have hq_fderiv : HasFDerivAt q
      ((ContinuousLinearMap.apply ℝ E3 v).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp x hfderivg_diff.hasFDerivAt
  have hq_diff : DifferentiableAt ℝ q x := hq_fderiv.differentiableAt
  have hgx_diff : DifferentiableAt ℝ g x := hg_at.differentiableAt two_ne_zero
  have hh_fderiv :
      fderiv ℝ hv x w =
        2 * (inner ℝ (g x) (fderiv ℝ (fderiv ℝ g) x w v) +
          inner ℝ (fderiv ℝ g x w) (fderiv ℝ g x v)) := by
    have h1 : fderiv ℝ (fun y => (2 : ℝ) * inner ℝ (g y) (q y)) x w =
        2 * fderiv ℝ (fun y => inner ℝ (g y) (q y)) x w := by
      rw [fderiv_const_mul (hgx_diff.inner ℝ hq_diff)]
      rfl
    change fderiv ℝ (fun y => (2 : ℝ) * inner ℝ (g y) (q y)) x w = _
    rw [h1, fderiv_inner_apply ℝ hgx_diff hq_diff w, hq_fderiv.fderiv]
    rfl
  rw [hh_fderiv]
  have hfg_ev : fderiv ℝ g =ᶠ[𝓝 x] (fun y => ContinuousLinearMap.id ℝ E3 - fderiv ℝ π y) := by
    filter_upwards [hU_nhds] with y hy
    have hπy : DifferentiableAt ℝ π y :=
      (hπ.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
    exact ((hasFDerivAt_id y).fun_sub hπy.hasFDerivAt).fderiv
  have hfg_x : fderiv ℝ g x = ContinuousLinearMap.id ℝ E3 - fderiv ℝ π x := hfg_ev.eq_of_nhds
  have hffg_x : fderiv ℝ (fderiv ℝ g) x = -fderiv ℝ (fderiv ℝ π) x := by
    rw [hfg_ev.fderiv_eq]
    have h1 := (hasFDerivAt_const (ContinuousLinearMap.id ℝ E3) x).fun_sub hfderivπ_diff.hasFDerivAt
    simpa only [zero_sub] using h1.fderiv
  rw [hfg_x, hffg_x]
  simp only [FunLike.coe_neg, FunLike.coe_sub, Pi.neg_apply,
    Pi.sub_apply, ContinuousLinearMap.id_apply, g]
  rw [inner_neg_right, real_inner_comm (fderiv ℝ (fderiv ℝ π) x w v) (x - π x), hsymm_π]
  ring

theorem main_proof : type_of% @OMA.S_mo_238688.main := by
  intro γ T hT hγ hper hinj hreg
  have hrange : Set.range γ = γ '' Set.Icc 0 T := range_eq_image_Icc hT hper
  have hcompact : IsCompact (Set.range γ) := by
    rw [hrange]
    exact isCompact_Icc.image hγ.continuous
  have hne : (Set.range γ).Nonempty := ⟨γ 0, Set.mem_range_self 0⟩
  have hchoose_local : ∀ t₀ : ℝ, ∃ (r η : ℝ) (τ : E3 → ℝ),
      0 < r ∧ 0 < η ∧
      ContDiffOn ℝ 2 τ (Metric.ball (γ t₀) r) ∧
      (∀ x ∈ Metric.ball (γ t₀) r, ∀ t ∈ Metric.ball t₀ η,
        inner ℝ (x - γ t) (deriv γ t) = 0 → t = τ x) ∧
      (∀ t ∈ Metric.ball t₀ η, dist (γ t) (γ t₀) < r / 2) :=
    exists_local_proj hγ hreg
  choose r η τ hr_pos hη_pos hτ_smooth hτ_uniq hγ_close using hchoose_local
  have hcover : Set.Icc 0 T ⊆ ⋃ t₀ ∈ Set.Icc 0 T, Metric.ball t₀ (η t₀ / 2) := by
    intro t ht
    exact Set.mem_biUnion ht (Metric.mem_ball_self (half_pos (hη_pos t)))
  obtain ⟨S_set, _, hS_fin, hS_cover_set⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun t₀ _ => Metric.isOpen_ball) hcover
  let S : Finset ℝ := hS_fin.toFinset
  have hS_cover : Set.Icc 0 T ⊆ ⋃ t₀ ∈ S, Metric.ball t₀ (η t₀ / 2) := by
    intro t ht
    obtain ⟨t₀, ht₀_mem, ht_ball⟩ := Set.mem_iUnion₂.mp (hS_cover_set ht)
    exact Set.mem_iUnion₂.mpr ⟨t₀, hS_fin.mem_toFinset.mpr ht₀_mem, ht_ball⟩
  have hS_ne : S.Nonempty := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_of_lt hT⟩
    obtain ⟨t₀, ht₀S, _⟩ := Set.mem_iUnion₂.mp (hS_cover h0)
    exact ⟨t₀, ht₀S⟩
  let η₀ : ℝ := S.inf' hS_ne (fun t₀ => η t₀ / 2)
  have hη₀_pos : 0 < η₀ :=
    (Finset.lt_inf'_iff hS_ne).mpr fun t₀ _ => half_pos (hη_pos t₀)
  have hη₀_le : ∀ t₀ ∈ S, η₀ ≤ η t₀ / 2 := fun t₀ ht₀ => Finset.inf'_le _ ht₀
  let r₀ : ℝ := S.inf' hS_ne r
  have hr₀_pos : 0 < r₀ :=
    (Finset.lt_inf'_iff hS_ne).mpr fun t₀ _ => hr_pos t₀
  have hr₀_le : ∀ t₀ ∈ S, r₀ ≤ r t₀ := fun t₀ ht₀ => Finset.inf'_le _ ht₀
  obtain ⟨ε₀, hε₀_pos, hsep⟩ := chord_arc_sep hT hγ.continuous hper hinj hη₀_pos
  let δ : ℝ := min (r₀ / 2) (ε₀ / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (by linarith)
  let U : Set E3 := {x : E3 | Metric.infDist x (Set.range γ) < δ}
  have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt (Set.range γ)) continuous_const
  have hrange_sub : Set.range γ ⊆ U := by
    intro x hx
    change Metric.infDist x (Set.range γ) < δ
    rw [Metric.infDist_zero_of_mem hx]
    exact hδ_pos
  have hex_closest : ∀ x : E3, ∃ y ∈ Set.range γ, dist x y = Metric.infDist x (Set.range γ) := by
    intro x
    obtain ⟨y, hy_mem, hy_eq⟩ := hcompact.exists_infDist_eq_dist hne x
    exact ⟨y, hy_mem, hy_eq.symm⟩
  let π : E3 → E3 := fun x => (hex_closest x).choose
  have hπ_mem : ∀ x : E3, π x ∈ Set.range γ := fun x => (hex_closest x).choose_spec.1
  have hπ_dist : ∀ x : E3, dist x (π x) = Metric.infDist x (Set.range γ) :=
    fun x => (hex_closest x).choose_spec.2
  have hlocal_chart : ∀ x₀ ∈ U, ∃ t₀ ∈ S, ∃ ρ > 0,
      Metric.ball x₀ ρ ⊆ Metric.ball (γ t₀) (r t₀) ∧
      ∀ x ∈ Metric.ball x₀ ρ, ∀ y ∈ Set.range γ,
        dist x y = Metric.infDist x (Set.range γ) → y = γ (τ t₀ x) := by
    intro x₀ hx₀
    have hπx₀_img : π x₀ ∈ γ '' Set.Icc 0 T := by
      rw [← hrange]
      exact hπ_mem x₀
    obtain ⟨t, ht_Icc, ht_eq⟩ := hπx₀_img
    have hdist_x₀t : dist x₀ (γ t) < δ := by
      rw [ht_eq, hπ_dist x₀]
      exact hx₀
    obtain ⟨t₀, ht₀S, ht_ball⟩ := Set.mem_iUnion₂.mp (hS_cover ht_Icc)
    have ht_dist : dist t t₀ < η t₀ / 2 := Metric.mem_ball.mp ht_ball
    have ht_ball_full : t ∈ Metric.ball t₀ (η t₀) := by
      rw [Metric.mem_ball]
      linarith [hη_pos t₀]
    have hγt_close : dist (γ t) (γ t₀) < r t₀ / 2 := hγ_close t₀ t ht_ball_full
    have hdist_x₀t₀ : dist x₀ (γ t₀) < r t₀ := by
      have htri := dist_triangle x₀ (γ t) (γ t₀)
      have hδ_le_r : δ ≤ r₀ / 2 := min_le_left _ _
      have hr₀_le_t₀ : r₀ ≤ r t₀ := hr₀_le t₀ ht₀S
      linarith
    have hdist_x₀t_eps : dist x₀ (γ t) < ε₀ / 2 := by
      have hδ_le_e : δ ≤ ε₀ / 4 := min_le_right _ _
      linarith
    let ρ : ℝ := min (r t₀ - dist x₀ (γ t₀)) (ε₀ / 2 - dist x₀ (γ t)) / 2
    have hρ_pos : 0 < ρ := by
      have h1 : 0 < r t₀ - dist x₀ (γ t₀) := sub_pos.mpr hdist_x₀t₀
      have h2 : 0 < ε₀ / 2 - dist x₀ (γ t) := sub_pos.mpr hdist_x₀t_eps
      exact half_pos (lt_min h1 h2)
    have hball_sub : Metric.ball x₀ ρ ⊆ Metric.ball (γ t₀) (r t₀) := by
      intro x hx
      rw [Metric.mem_ball] at hx ⊢
      have hρ_le1 : ρ ≤ (r t₀ - dist x₀ (γ t₀)) / 2 := by
        dsimp [ρ]
        exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have htri := dist_triangle x x₀ (γ t₀)
      linarith
    refine ⟨t₀, ht₀S, ρ, hρ_pos, hball_sub, fun x hx y hy hxy => ?_⟩
    obtain ⟨s, rfl⟩ := hy
    have hx_dist : dist x x₀ < ρ := Metric.mem_ball.mp hx
    have hρ_le2 : ρ ≤ (ε₀ / 2 - dist x₀ (γ t)) / 2 := by
      dsimp [ρ]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hdist_xt : dist x (γ t) ≤ dist x x₀ + dist x₀ (γ t) := dist_triangle x x₀ (γ t)
    have hdist_xs : dist x (γ s) ≤ dist x (γ t) := by
      rw [hxy]
      exact Metric.infDist_le_dist_of_mem (Set.mem_range_self t)
    have hdist_st : dist (γ s) (γ t) < ε₀ := by
      have htri := dist_triangle (γ s) x (γ t)
      rw [dist_comm (γ s) x] at htri
      linarith
    obtain ⟨k, hk_lt⟩ := hsep s t hdist_st
    let s' : ℝ := s - (k : ℝ) * T
    have hs'_eq : γ s' = γ s := hper.sub_int_mul_eq k
    have hs'_ball : s' ∈ Metric.ball t₀ (η t₀) := by
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |s' - t| < η₀ := by
        have : s' - t = s - (t + (k : ℝ) * T) := by simp [s']; ring
        rw [this]
        exact hk_lt
      have h2 : |t - t₀| < η t₀ / 2 := by rwa [Real.dist_eq] at ht_dist
      have h3 : η₀ ≤ η t₀ / 2 := hη₀_le t₀ ht₀S
      have htri : |s' - t₀| ≤ |s' - t| + |t - t₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (s' - t) (t - t₀)
      linarith
    have hmin_s' : dist x (γ s') = Metric.infDist x (Set.range γ) := by
      rw [hs'_eq]
      exact hxy
    have hfermat : inner ℝ (x - γ s') (deriv γ s') = 0 := fermat_closest hγ hmin_s'
    have hs'_tau : s' = τ t₀ x := hτ_uniq t₀ x (hball_sub hx) s' hs'_ball hfermat
    rw [← hs'_eq, hs'_tau]
  have huniq : ∀ x ∈ U,
      π x ∈ Set.range γ ∧
      dist x (π x) = Metric.infDist x (Set.range γ) ∧
      ∀ y ∈ Set.range γ, dist x y = Metric.infDist x (Set.range γ) → y = π x := by
    intro x hx
    refine ⟨hπ_mem x, hπ_dist x, fun y hy hxy => ?_⟩
    obtain ⟨t₀, _, ρ, hρ_pos, _, hchart⟩ := hlocal_chart x hx
    have hx_self : x ∈ Metric.ball x ρ := Metric.mem_ball_self hρ_pos
    rw [hchart x hx_self y hy hxy, hchart x hx_self (π x) (hπ_mem x) (hπ_dist x)]
  have hπ_smooth : ContDiffOn ℝ 2 π U := by
    intro x₀ hx₀
    obtain ⟨t₀, _, ρ, hρ_pos, hball_sub, hchart⟩ := hlocal_chart x₀ hx₀
    have hcomp_on : ContDiffOn ℝ 2 (fun x => γ (τ t₀ x)) (Metric.ball (γ t₀) (r t₀)) :=
      (hγ.of_le (by decide)).comp_contDiffOn (hτ_smooth t₀)
    have hcomp_at : ContDiffAt ℝ 2 (fun x => γ (τ t₀ x)) x₀ :=
      hcomp_on.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_sub (Metric.mem_ball_self hρ_pos)))
    have hev : π =ᶠ[𝓝 x₀] (fun x => γ (τ t₀ x)) := by
      filter_upwards [Metric.ball_mem_nhds x₀ hρ_pos] with x hx
      exact hchart x hx (π x) (hπ_mem x) (hπ_dist x)
    exact (hcomp_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hsq_eq : ∀ y ∈ U, Metric.infDist y (Set.range γ) ^ 2 = ‖y - π y‖ ^ 2 := by
    intro y _
    rw [← hπ_dist y, dist_eq_norm]
  obtain ⟨hf_smooth, hhess⟩ := hessian_sq_dist hU_open hπ_smooth hsq_eq
  exact ⟨U, π, hU_open, hrange_sub, huniq, hπ_smooth, hf_smooth, hhess⟩

end OMA.P_mo_238688

theorem OMA.solution : type_of% @OMA.S_mo_238688.main :=
  OMA.P_mo_238688.main_proof
