import OMAStatements.S_mo_256620

namespace OMA.M_mo_256620

open scoped ContDiff Topology Interval
open MeasureTheory Metric Set Filter

private lemma contDiffOn_infty_of_forall_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {g : E → F} (h : ∀ x ∈ s, ContDiffAt ℝ ∞ g x) :
    ContDiffOn ℝ ∞ g s := by
  rw [contDiffOn_infty]
  intro n
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨u, hu, hgu⟩ := ((contDiffAt_infty.mp (h x hx)) n).contDiffOn (le_refl _) (by simp)
  obtain ⟨v, hv_sub, hv_open, hxv⟩ := _root_.mem_nhds_iff.mp hu
  exact ⟨v, hv_open, hxv, hgu.mono (Set.inter_subset_right.trans hv_sub)⟩

private lemma isInvertible_complex_mul {c : ℂ} (hc : c ≠ 0) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).IsInvertible := by
  let e : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun z => c * z
      invFun := fun z => c⁻¹ * z
      map_add' := fun a b => mul_add c a b
      map_smul' := fun r a => by simp; ring
      left_inv := fun z => by simp [hc]
      right_inv := fun z => by simp [hc]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  refine ⟨e, ?_⟩
  ext z
  simp [e, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

private lemma fderiv_comp_inr_eq_mul {d : ℕ} {f : (Fin d → ℝ) × ℂ → ℂ} {x : Fin d → ℝ} {ζ : ℂ}
    (hf_diff : DifferentiableAt ℝ f (x, ζ)) (hζ_diff : DifferentiableAt ℂ (fun z => f (x, z)) ζ) :
    fderiv ℝ f (x, ζ) ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℂ =
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z => f (x, z)) ζ)).restrictScalars ℝ := by
  have h1 : HasFDerivAt (fun z => f (x, z))
      (fderiv ℝ f (x, ζ) ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℂ) ζ := by
    have hinr : HasFDerivAt (fun z : ℂ => (x, z)) (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℂ) ζ :=
      (hasFDerivAt_const x ζ).prodMk (hasFDerivAt_id ζ)
    exact hf_diff.hasFDerivAt.comp ζ hinr
  have h2 : HasFDerivAt (fun z => f (x, z))
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z => f (x, z)) ζ)).restrictScalars ℝ) ζ :=
    (hζ_diff.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  exact h1.unique h2

private lemma deriv_eq_fderiv_one {d : ℕ} {f : (Fin d → ℝ) × ℂ → ℂ} {x : Fin d → ℝ} {ζ : ℂ}
    (hf_diff : DifferentiableAt ℝ f (x, ζ)) (hζ_diff : DifferentiableAt ℂ (fun z => f (x, z)) ζ) :
    deriv (fun z => f (x, z)) ζ = fderiv ℝ f (x, ζ) (0, 1) := by
  have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (fderiv_comp_inr_eq_mul hf_diff hζ_diff)
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using h.symm

private lemma contDiffAt_intervalIntegral_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {S : Set E} {V : Set ℝ} (hS : IsOpen S) (hV : IsOpen V) (hIcc : Icc (0 : ℝ) 1 ⊆ V) :
    ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (G : E × ℝ → F), ContDiffOn ℝ ∞ G (S ×ˢ V) →
      ∀ p ∈ S, ContDiffAt ℝ n (fun q => ∫ t in (0 : ℝ)..1, G (q, t)) p := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ G hG p hp
    rw [Nat.cast_zero, contDiffAt_zero]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS p hp
    have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
    have hcb : closedBall p (δ / 2) ⊆ S :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    have hK_sub : closedBall p (δ / 2) ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ V :=
      Set.prod_mono hcb hIcc
    have hK_cpt : IsCompact (closedBall p (δ / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall p (δ / 2)).prod isCompact_Icc
    have hG_cont : ContinuousOn G (S ×ˢ V) := hG.continuousOn
    obtain ⟨M, hM⟩ := (hK_cpt.bddAbove_image (hG_cont.mono hK_sub).norm)
    have h_ball_mem : ball p (δ / 2) ∈ 𝓝 p := ball_mem_nhds p hδ2_pos
    refine ⟨ball p (δ / 2), h_ball_mem, fun q hq => ContinuousAt.continuousWithinAt ?_⟩
    have hq_mem : ball p (δ / 2) ∈ 𝓝 q := isOpen_ball.mem_nhds hq
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
    · filter_upwards [hq_mem] with q₁ hq₁
      have hq₁S : q₁ ∈ S := hcb (ball_subset_closedBall hq₁)
      have hq₁_cont : ContinuousOn (fun t => G (q₁, t)) (Icc 0 1) := by
        refine hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro t ht
        exact ⟨hq₁S, hIcc ht⟩
      have hq₁_uIoc : ContinuousOn (fun t => G (q₁, t)) (Set.uIoc 0 1) := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hq₁_cont.mono Ioc_subset_Icc_self
      exact hq₁_uIoc.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hq_mem] with q₁ hq₁
      apply Filter.Eventually.of_forall
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact hM ⟨(q₁, t), ⟨ball_subset_closedBall hq₁, Ioc_subset_Icc_self ht⟩, rfl⟩
    · exact intervalIntegrable_const
    · apply Filter.Eventually.of_forall
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hqt : (q, t) ∈ S ×ˢ V := ⟨hcb (ball_subset_closedBall hq), hIcc (Ioc_subset_Icc_self ht)⟩
      have hG_at : ContinuousAt G (q, t) := hG_cont.continuousAt ((hS.prod hV).mem_nhds hqt)
      have hqt_at : ContinuousAt (fun q₁ : E => (q₁, t)) q :=
        continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (f := fun q₁ : E => (q₁, t)) hG_at hqt_at
  | succ n ih =>
    intro F _ _ _ G hG p hp
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    let G' : E × ℝ → (E →L[ℝ] F) := fun qt =>
      fderiv ℝ G qt ∘L ContinuousLinearMap.inl ℝ E ℝ
    have hG'_smooth : ContDiffOn ℝ ∞ G' (S ×ˢ V) := by
      have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ G) (S ×ˢ V) :=
        hG.fderiv_of_isOpen (hS.prod hV) (by simp)
      have hcompL : ContDiff ℝ ∞ (fun L : E × ℝ →L[ℝ] F => L ∘L ContinuousLinearMap.inl ℝ E ℝ) :=
        ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)).contDiff
      exact hcompL.comp_contDiffOn hfderiv
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS p hp
    have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
    have hcb : closedBall p (δ / 2) ⊆ S :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    have hK_sub : closedBall p (δ / 2) ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ V :=
      Set.prod_mono hcb hIcc
    have hK_cpt : IsCompact (closedBall p (δ / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall p (δ / 2)).prod isCompact_Icc
    have hG_cont : ContinuousOn G (S ×ˢ V) := hG.continuousOn
    have hG'_cont : ContinuousOn G' (S ×ˢ V) := hG'_smooth.continuousOn
    obtain ⟨M, hM⟩ := hK_cpt.bddAbove_image (hG'_cont.mono hK_sub).norm
    refine ⟨fun q => ∫ t in (0 : ℝ)..1, G' (q, t), ?_, ih (E →L[ℝ] F) G' hG'_smooth p hp⟩
    refine ⟨ball p (δ / 2), ball_mem_nhds p hδ2_pos, fun q hq => ?_⟩
    have hqS : q ∈ S := hcb (ball_subset_closedBall hq)
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := ball p (δ / 2)) (bound := fun _ => M) (F := fun q t => G (q, t)) (F' := fun q t => G' (q, t))
    · exact isOpen_ball.mem_nhds hq
    · filter_upwards [isOpen_ball.mem_nhds hq] with q₁ hq₁
      have hq₁S : q₁ ∈ S := hcb (ball_subset_closedBall hq₁)
      have hc : ContinuousOn (fun t => G (q₁, t)) (Icc 0 1) := by
        refine hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro t ht
        exact ⟨hq₁S, hIcc ht⟩
      have hc_uIoc : ContinuousOn (fun t => G (q₁, t)) (Set.uIoc 0 1) := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hc.mono Ioc_subset_Icc_self
      exact hc_uIoc.aestronglyMeasurable measurableSet_uIoc
    · have hc : ContinuousOn (fun t => G (q, t)) (Icc 0 1) := by
        refine hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro t ht
        exact ⟨hqS, hIcc ht⟩
      exact hc.intervalIntegrable_of_Icc (by norm_num)
    · have hc : ContinuousOn (fun t => G' (q, t)) (Icc 0 1) := by
        refine hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro t ht
        exact ⟨hqS, hIcc ht⟩
      have hc_uIoc : ContinuousOn (fun t => G' (q, t)) (Set.uIoc 0 1) := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hc.mono Ioc_subset_Icc_self
      exact hc_uIoc.aestronglyMeasurable measurableSet_uIoc
    · apply Filter.Eventually.of_forall
      intro t ht q₁ hq₁
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact hM ⟨(q₁, t), ⟨ball_subset_closedBall hq₁, Ioc_subset_Icc_self ht⟩, rfl⟩
    · exact intervalIntegrable_const
    · apply Filter.Eventually.of_forall
      intro t ht q₁ hq₁
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hqt : (q₁, t) ∈ S ×ˢ V := ⟨hcb (ball_subset_closedBall hq₁), hIcc (Ioc_subset_Icc_self ht)⟩
      have hG_diff : DifferentiableAt ℝ G (q₁, t) :=
        (hG.differentiableOn (by simp)).differentiableAt ((hS.prod hV).mem_nhds hqt)
      have hinl : HasFDerivAt (fun x => (x, t)) (ContinuousLinearMap.inl ℝ E ℝ) q₁ :=
        (hasFDerivAt_id q₁).prodMk (hasFDerivAt_const t q₁)
      exact hG_diff.hasFDerivAt.comp q₁ hinl

private lemma contDiffOn_intervalIntegral {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} {V : Set ℝ} (hS : IsOpen S) (hV : IsOpen V) (hIcc : Icc (0 : ℝ) 1 ⊆ V)
    {G : E × ℝ → F} (hG : ContDiffOn ℝ ∞ G (S ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun q => ∫ t in (0 : ℝ)..1, G (q, t)) S := by
  apply contDiffOn_infty_of_forall_contDiffAt
  intro p hp
  rw [contDiffAt_infty]
  intro n
  exact contDiffAt_intervalIntegral_aux hS hV hIcc n F G hG p hp

end OMA.M_mo_256620

open scoped ContDiff Topology Interval
open MeasureTheory Metric Set Filter OMA.M_mo_256620

theorem OMA.solution : type_of% @OMA.S_mo_256620.main := by
  intro d Ω U f x₀ ζ₀ hΩ hU hx₀ hζ₀ hf_smooth hf_hol hf_zero hf_deriv
  have hΩU_open : IsOpen (Ω ×ˢ U) := hΩ.prod hU
  have hf_at : ContDiffAt ℝ ∞ f (x₀, ζ₀) :=
    hf_smooth.contDiffAt (hΩU_open.mem_nhds ⟨hx₀, hζ₀⟩)
  have h_inv₀ : (fderiv ℝ f (x₀, ζ₀) ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℂ).IsInvertible := by
    rw [fderiv_comp_inr_eq_mul (hf_at.differentiableAt (by simp))
      ((hf_hol x₀ hx₀).differentiableAt (hU.mem_nhds hζ₀))]
    exact isInvertible_complex_mul hf_deriv
  let lam := hf_at.implicitFunction (by simp) h_inv₀
  have hlam_self : lam x₀ = ζ₀ := hf_at.implicitFunction_apply_self (by simp) h_inv₀
  have hlam_zero : ∀ᶠ x in 𝓝 x₀, f (x, lam x) = 0 := by
    filter_upwards [hf_at.eventually_apply_implicitFunction (by simp) h_inv₀] with x hx
    exact hx.trans hf_zero
  have hlam_smooth₀ : ContDiffAt ℝ ∞ lam x₀ :=
    hf_at.contDiffAt_implicitFunction (by simp) h_inv₀
  have hlam_cont₀ : ContinuousAt lam x₀ := hlam_smooth₀.continuousAt
  have hfderiv_cont : ContinuousOn (fun p => fderiv ℝ f p (0, 1)) (Ω ×ˢ U) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) (Ω ×ˢ U) :=
      hf_smooth.fderiv_of_isOpen hΩU_open (by simp)
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : Fin d → ℝ), (1 : ℂ))).continuous.comp_continuousOn
      hfd.continuousOn
  have hfd_ne₀ : fderiv ℝ f (x₀, ζ₀) (0, 1) ≠ 0 := by
    rw [← deriv_eq_fderiv_one (hf_at.differentiableAt (by simp))
      ((hf_hol x₀ hx₀).differentiableAt (hU.mem_nhds hζ₀))]
    exact hf_deriv
  have h_ev_eq : ∀ᶠ x in 𝓝 x₀, ∀ᶠ v in 𝓝 (x, lam x), f v = 0 ↔ lam v.1 = v.2 := by
    have h1 : ∀ᶠ u in 𝓝 (x₀, ζ₀), ∀ᶠ v in 𝓝 u, f v = 0 ↔ lam v.1 = v.2 := by
      have h0 : ∀ᶠ v in 𝓝 (x₀, ζ₀), f v = 0 ↔ lam v.1 = v.2 := by
        filter_upwards [hf_at.eventually_apply_eq_iff_implicitFunction (by simp) h_inv₀] with v hv
        simpa [hf_zero, lam] using hv
      exact h0.eventually_nhds
    have h1' : ∀ᶠ u in 𝓝 (x₀, lam x₀), ∀ᶠ v in 𝓝 u, f v = 0 ↔ lam v.1 = v.2 := by
      rw [hlam_self]
      exact h1
    exact (continuousAt_id.prodMk hlam_cont₀).eventually h1'
  have h_ev_mem : ∀ᶠ x in 𝓝 x₀, (x, lam x) ∈ Ω ×ˢ U := by
    have hmem₀ : ∀ᶠ u in 𝓝 (x₀, lam x₀), u ∈ Ω ×ˢ U := by
      rw [hlam_self]
      exact hΩU_open.mem_nhds ⟨hx₀, hζ₀⟩
    exact (continuousAt_id.prodMk hlam_cont₀).eventually hmem₀
  have h_ev_ne : ∀ᶠ x in 𝓝 x₀, fderiv ℝ f (x, lam x) (0, 1) ≠ 0 := by
    have h_ne₀ : ∀ᶠ u in 𝓝 (x₀, ζ₀), fderiv ℝ f u (0, 1) ≠ 0 :=
      (hfderiv_cont.continuousAt (hΩU_open.mem_nhds ⟨hx₀, hζ₀⟩)).eventually_ne hfd_ne₀
    have h_ne_u : ∀ᶠ u in 𝓝 (x₀, lam x₀), fderiv ℝ f u (0, 1) ≠ 0 := by
      rw [hlam_self]
      exact h_ne₀
    exact (continuousAt_id.prodMk hlam_cont₀).eventually h_ne_u
  have h_ev_smooth : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ lam x := by
    filter_upwards [h_ev_mem, hlam_zero, h_ev_ne, h_ev_eq] with x hx_mem hx_zero hx_ne hx_eq
    have hf_x : ContDiffAt ℝ ∞ f (x, lam x) := hf_smooth.contDiffAt (hΩU_open.mem_nhds hx_mem)
    have h_deriv_x : deriv (fun z => f (x, z)) (lam x) ≠ 0 := by
      rw [deriv_eq_fderiv_one (hf_x.differentiableAt (by simp))
        ((hf_hol x hx_mem.1).differentiableAt (hU.mem_nhds hx_mem.2))]
      exact hx_ne
    have h_inv_x : (fderiv ℝ f (x, lam x) ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℂ).IsInvertible := by
      rw [fderiv_comp_inr_eq_mul (hf_x.differentiableAt (by simp))
        ((hf_hol x hx_mem.1).differentiableAt (hU.mem_nhds hx_mem.2))]
      exact isInvertible_complex_mul h_deriv_x
    let lam_x := hf_x.implicitFunction (by simp) h_inv_x
    have hlam_x_self : lam_x x = lam x := hf_x.implicitFunction_apply_self (by simp) h_inv_x
    have hlam_x_smooth : ContDiffAt ℝ ∞ lam_x x :=
      hf_x.contDiffAt_implicitFunction (by simp) h_inv_x
    have h_eq_nhds : lam =ᶠ[𝓝 x] lam_x := by
      have h_imp_x : ∀ᶠ y in 𝓝 x, f (y, lam_x y) = 0 := by
        filter_upwards [hf_x.eventually_apply_implicitFunction (by simp) h_inv_x] with y hy
        exact hy.trans hx_zero
      have h_mem_x : ∀ᶠ y in 𝓝 x, f (y, lam_x y) = 0 ↔ lam y = lam_x y :=
        (continuousAt_id.prodMk hlam_x_smooth.continuousAt).eventually (by simpa [hlam_x_self] using hx_eq)
      filter_upwards [h_imp_x, h_mem_x] with y hy1 hy2
      exact hy2.mp hy1
    exact hlam_x_smooth.congr_of_eventuallyEq h_eq_nhds
  obtain ⟨s₀, hs₀_pos, hs₀_sub⟩ := Metric.isOpen_iff.mp hU ζ₀ hζ₀
  have h_ev_ball : ∀ᶠ x in 𝓝 x₀, lam x ∈ ball ζ₀ (s₀ / 4) := by
    have hb : ∀ᶠ y in 𝓝 ζ₀, y ∈ ball ζ₀ (s₀ / 4) := ball_mem_nhds ζ₀ (by linarith)
    exact hlam_cont₀.eventually (by simpa [hlam_self] using hb)
  have h_all : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ∧ ContDiffAt ℝ ∞ lam x ∧ f (x, lam x) = 0 ∧ lam x ∈ ball ζ₀ (s₀ / 4) := by
    filter_upwards [hΩ.mem_nhds hx₀, h_ev_smooth, hlam_zero, h_ev_ball] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp h_all
  let Ω₁ : Set (Fin d → ℝ) := ball x₀ r₁
  let U₁ : Set ℂ := ball ζ₀ (s₀ / 4)
  let V : Set ℝ := Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)
  have hΩ₁_open : IsOpen Ω₁ := isOpen_ball
  have hU₁_open : IsOpen U₁ := isOpen_ball
  have hV_open : IsOpen V := isOpen_Ioo
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ V := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΩ₁_sub : Ω₁ ⊆ Ω := fun x hx => (hr₁_sub hx).1
  have hU₁_sub : U₁ ⊆ U := fun ζ hζ => hs₀_sub (mem_ball.mpr (by linarith [mem_ball.mp hζ]))
  have hlam_on₁ : ContDiffOn ℝ ∞ lam Ω₁ :=
    contDiffOn_infty_of_forall_contDiffAt fun x hx => (hr₁_sub hx).2.1
  have hseg_sub : ∀ (x : Fin d → ℝ) (ζ : ℂ) (t : ℝ),
      x ∈ Ω₁ → ζ ∈ U₁ → t ∈ V → lam x + (t : ℂ) * (ζ - lam x) ∈ U := by
    intro x ζ t hx hζ ht
    apply hs₀_sub
    rw [mem_ball, dist_eq_norm]
    have hx_lam : ‖lam x - ζ₀‖ < s₀ / 4 := by
      simpa [dist_eq_norm] using (hr₁_sub hx).2.2.2
    have hζ_norm : ‖ζ - ζ₀‖ < s₀ / 4 := by simpa [U₁, dist_eq_norm] using hζ
    have ht_abs : |t| < 3 / 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    calc ‖lam x + (t : ℂ) * (ζ - lam x) - ζ₀‖
        = ‖(lam x - ζ₀) + (t : ℂ) * ((ζ - ζ₀) - (lam x - ζ₀))‖ := by ring_nf
      _ ≤ ‖lam x - ζ₀‖ + ‖(t : ℂ) * ((ζ - ζ₀) - (lam x - ζ₀))‖ := norm_add_le _ _
      _ = ‖lam x - ζ₀‖ + |t| * ‖(ζ - ζ₀) - (lam x - ζ₀)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖lam x - ζ₀‖ + |t| * (‖ζ - ζ₀‖ + ‖lam x - ζ₀‖) := by
          gcongr; exact norm_sub_le _ _
      _ < s₀ / 4 + (3 / 2) * (s₀ / 4 + s₀ / 4) := by
          have h1 : |t| * (‖ζ - ζ₀‖ + ‖lam x - ζ₀‖) < (3 / 2) * (s₀ / 4 + s₀ / 4) := by
            apply mul_lt_mul'
            · exact le_of_lt ht_abs
            · linarith
            · positivity
            · norm_num
          linarith
      _ = s₀ := by ring
  let e₀ : (Fin d → ℝ) × ℂ → ℂ := fun p => dslope (fun z => f (p.1, z)) (lam p.1) p.2
  let G : ((Fin d → ℝ) × ℂ) × ℝ → ℂ := fun pt =>
    fderiv ℝ f (pt.1.1, lam pt.1.1 + (pt.2 : ℂ) * (pt.1.2 - lam pt.1.1)) (0, 1)
  have hG_smooth : ContDiffOn ℝ ∞ G ((Ω₁ ×ˢ U₁) ×ˢ V) := by
    have hfderiv : ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p (0, 1)) (Ω ×ˢ U) := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) (Ω ×ˢ U) :=
        hf_smooth.fderiv_of_isOpen hΩU_open (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℂ ((0 : Fin d → ℝ), (1 : ℂ))).contDiff).comp_contDiffOn hfd
    have hmap : ContDiffOn ℝ ∞
        (fun pt : ((Fin d → ℝ) × ℂ) × ℝ => (pt.1.1, lam pt.1.1 + (pt.2 : ℂ) * (pt.1.2 - lam pt.1.1)))
        ((Ω₁ ×ˢ U₁) ×ˢ V) := by
      have hp1 : ContDiffOn ℝ ∞ (fun pt : ((Fin d → ℝ) × ℂ) × ℝ => pt.1.1) ((Ω₁ ×ˢ U₁) ×ˢ V) :=
        (contDiff_fst.comp contDiff_fst).contDiffOn
      have hp2 : ContDiffOn ℝ ∞ (fun pt : ((Fin d → ℝ) × ℂ) × ℝ => pt.1.2) ((Ω₁ ×ˢ U₁) ×ˢ V) :=
        (contDiff_snd.comp contDiff_fst).contDiffOn
      have hlam_pt : ContDiffOn ℝ ∞ (fun pt : ((Fin d → ℝ) × ℂ) × ℝ => lam pt.1.1) ((Ω₁ ×ˢ U₁) ×ˢ V) :=
        hlam_on₁.comp hp1 (fun pt hpt => hpt.1.1)
      have ht_pt : ContDiffOn ℝ ∞ (fun pt : ((Fin d → ℝ) × ℂ) × ℝ => (pt.2 : ℂ)) ((Ω₁ ×ˢ U₁) ×ˢ V) :=
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
      exact hp1.prodMk (hlam_pt.add (ht_pt.mul (hp2.sub hlam_pt)))
    refine hfderiv.comp hmap ?_
    rintro ⟨⟨x, ζ⟩, t⟩ ⟨⟨hx, hζ⟩, ht⟩
    exact ⟨hΩ₁_sub hx, hseg_sub x ζ t hx hζ ht⟩
  have he₀_eq_int : ∀ p ∈ Ω₁ ×ˢ U₁, e₀ p = ∫ t in (0 : ℝ)..1, G (p, t) := by
    rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
    have h_deriv_seg : ∀ t ∈ Icc (0 : ℝ) 1,
        G ((x, ζ), t) = deriv (fun z => f (x, z)) (lam x + (t : ℂ) * (ζ - lam x)) := by
      intro t ht
      have hzt : lam x + (t : ℂ) * (ζ - lam x) ∈ U := hseg_sub x ζ t hx hζ (hIcc_sub ht)
      have hxt : (x, lam x + (t : ℂ) * (ζ - lam x)) ∈ Ω ×ˢ U := ⟨hΩ₁_sub hx, hzt⟩
      have hf_diff : DifferentiableAt ℝ f (x, lam x + (t : ℂ) * (ζ - lam x)) :=
        (hf_smooth.differentiableOn (by simp)).differentiableAt (hΩU_open.mem_nhds hxt)
      have hz_diff : DifferentiableAt ℂ (fun z => f (x, z)) (lam x + (t : ℂ) * (ζ - lam x)) :=
        (hf_hol x (hΩ₁_sub hx)).differentiableAt (hU.mem_nhds hzt)
      exact (deriv_eq_fderiv_one hf_diff hz_diff).symm
    by_cases hζ_eq : ζ = lam x
    · subst hζ_eq
      have h_eq : ∀ t ∈ Icc (0 : ℝ) 1, G ((x, lam x), t) = G ((x, lam x), 0) := by
        intro t ht; simp [G]
      rw [intervalIntegral.integral_congr (fun t ht => h_eq t (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht))]
      simp only [e₀, dslope_same, intervalIntegral.integral_const, sub_zero, one_smul]
      simpa using (h_deriv_seg 0 (by norm_num)).symm
    · have h_sub_ne : ζ - lam x ≠ 0 := sub_ne_zero.mpr hζ_eq
      have he₀_sl : e₀ (x, ζ) = (ζ - lam x)⁻¹ * f (x, ζ) := by
        simp only [e₀, dslope_of_ne _ hζ_eq, slope, (hr₁_sub hx).2.2.1, vsub_eq_sub, sub_zero, smul_eq_mul]
      let φ : ℝ → ℂ := fun t => f (x, lam x + (t : ℂ) * (ζ - lam x))
      have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt φ ((ζ - lam x) * G ((x, ζ), t)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hzt : lam x + (t : ℂ) * (ζ - lam x) ∈ U := hseg_sub x ζ t hx hζ (hIcc_sub ht)
        have hz_diff : HasDerivAt (fun z => f (x, z)) (G ((x, ζ), t)) (lam x + (t : ℂ) * (ζ - lam x)) := by
          rw [h_deriv_seg t ht]
          exact ((hf_hol x (hΩ₁_sub hx)).differentiableAt (hU.mem_nhds hzt)).hasDerivAt
        have hγ : HasDerivAt (fun s : ℝ => lam x + (s : ℂ) * (ζ - lam x)) (ζ - lam x) t := by
          have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
            Complex.ofRealCLM.hasDerivAt
          simpa using ((hof.mul_const (ζ - lam x)).const_add (lam x))
        have hz_fderiv : HasFDerivAt (fun z => f (x, z))
            ((ContinuousLinearMap.toSpanSingleton ℂ (G ((x, ζ), t))).restrictScalars ℝ)
            (lam x + (t : ℂ) * (ζ - lam x)) :=
          hz_diff.hasFDerivAt.restrictScalars ℝ
        have hγ_fderiv : HasFDerivAt (fun s : ℝ => lam x + (s : ℂ) * (ζ - lam x))
            (ContinuousLinearMap.toSpanSingleton ℝ (ζ - lam x)) t :=
          hγ.hasFDerivAt
        have hcomp_fderiv := hz_fderiv.comp t hγ_fderiv
        have h_eq_d : (((ContinuousLinearMap.toSpanSingleton ℂ (G ((x, ζ), t))).restrictScalars ℝ).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (ζ - lam x))) 1 =
            (ζ - lam x) * G ((x, ζ), t) := by
          simp [ContinuousLinearMap.toSpanSingleton_apply]
        rw [← h_eq_d]
        exact hcomp_fderiv.hasDerivAt
      have hG_cont_t : ContinuousOn (fun t => (ζ - lam x) * G ((x, ζ), t)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine continuous_const.continuousOn.mul ?_
        refine hG_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro t ht
        exact ⟨⟨hx, hζ⟩, hIcc_sub ht⟩
      have h_ftc : ∫ t in (0 : ℝ)..1, deriv φ t = φ 1 - φ 0 :=
        intervalIntegral.integral_deriv_eq_sub (fun t ht => (hφ_deriv t ht).differentiableAt)
          ((hG_cont_t.congr (fun t ht => (hφ_deriv t ht).deriv)).intervalIntegrable)
      rw [intervalIntegral.integral_congr (fun t ht => (hφ_deriv t ht).deriv)] at h_ftc
      have hφ10 : φ 1 - φ 0 = f (x, ζ) := by
        simp [φ, (hr₁_sub hx).2.2.1]
      rw [intervalIntegral.integral_const_mul, hφ10] at h_ftc
      rw [he₀_sl, ← h_ftc, ← mul_assoc, inv_mul_cancel₀ h_sub_ne, one_mul]
  have he₀_smooth₁ : ContDiffOn ℝ ∞ e₀ (Ω₁ ×ˢ U₁) :=
    (contDiffOn_intervalIntegral (hΩ₁_open.prod hU₁_open) hV_open hIcc_sub hG_smooth).congr he₀_eq_int
  have hx₀_mem₁ : x₀ ∈ Ω₁ := mem_ball_self hr₁_pos
  have hζ₀_mem₁ : ζ₀ ∈ U₁ := mem_ball_self (by linarith)
  have he₀_ne₀ : e₀ (x₀, ζ₀) ≠ 0 := by
    simpa [e₀, hlam_self, dslope_same] using hf_deriv
  have he₀_cont₀ : ContinuousAt e₀ (x₀, ζ₀) :=
    he₀_smooth₁.continuousOn.continuousAt ((hΩ₁_open.prod hU₁_open).mem_nhds ⟨hx₀_mem₁, hζ₀_mem₁⟩)
  have he₀_ev_ne : ∀ᶠ p in 𝓝 (x₀, ζ₀), p ∈ Ω₁ ×ˢ U₁ ∧ e₀ p ≠ 0 := by
    filter_upwards [(hΩ₁_open.prod hU₁_open).mem_nhds ⟨hx₀_mem₁, hζ₀_mem₁⟩,
      he₀_cont₀.eventually_ne he₀_ne₀] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at he₀_ev_ne
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := he₀_ev_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp hQ
  let Ω' : Set (Fin d → ℝ) := ball x₀ r
  let U' : Set ℂ := ball ζ₀ s
  refine ⟨Ω', U', lam, e₀, isOpen_ball, mem_ball_self hr_pos, ?_, isOpen_ball, mem_ball_self hs_pos,
    ?_, ?_, hlam_self, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => hΩ₁_sub (hPQ (hr_sub hx) (mem_of_mem_nhds hQ)).1.1
  · exact fun ζ hζ => hU₁_sub (hPQ (mem_of_mem_nhds hP) (hs_sub hζ)).1.2
  · exact hlam_on₁.mono fun x hx => (hPQ (hr_sub hx) (mem_of_mem_nhds hQ)).1.1
  · exact he₀_smooth₁.mono fun p hp => (hPQ (hr_sub hp.1) (hs_sub hp.2)).1
  · intro x hx
    have hx₁ : x ∈ Ω₁ := (hPQ (hr_sub hx) (mem_of_mem_nhds hQ)).1.1
    have hlam_x_U : lam x ∈ U := hU₁_sub (hr₁_sub hx₁).2.2.2
    have h_diff_U : DifferentiableOn ℂ (fun ζ => e₀ (x, ζ)) U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds hlam_x_U)).mpr (hf_hol x (hΩ₁_sub hx₁))
    exact h_diff_U.mono fun ζ hζ => hU₁_sub (hPQ (hr_sub hx) (hs_sub hζ)).1.2
  · intro x hx ζ hζ
    exact (hPQ (hr_sub hx) (hs_sub hζ)).2
  · intro x hx ζ _
    have hx₁ : x ∈ Ω₁ := (hPQ (hr_sub hx) (mem_of_mem_nhds hQ)).1.1
    have h := sub_smul_dslope (fun z => f (x, z)) (lam x) ζ
    rw [smul_eq_mul, (hr₁_sub hx₁).2.2.1, sub_zero, mul_comm] at h
    exact h.symm
