import OMAStatements.S_mo_445760
import Mathlib
open OMA.S_mo_445760 Filter
open scoped ContDiff Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_445760.main := by
  intro U f hU h0 hc hs
  constructor
  · rintro ⟨H, hH, hloc⟩
    let e : P → P := fun x => ‖x‖ • x
    let g : P → P := fun x => (Real.sqrt ‖x‖)⁻¹ • x
    have he0 : e 0 = 0 := by simp [e]
    have he (x : P) : ‖e x‖ = ‖x‖ ^ 2 := by simp [e, norm_smul, pow_two]
    have hg (x : P) : ‖g x‖ = Real.sqrt ‖x‖ := by
      by_cases hx : x = 0
      · simp [hx, g]
      · have hp := Real.sqrt_pos.2 (norm_pos_iff.2 hx)
        calc
          ‖g x‖ = (Real.sqrt ‖x‖)⁻¹ * ‖x‖ := by simp [g, norm_smul, abs_of_nonneg, Real.sqrt_nonneg]
          _ = Real.sqrt ‖x‖ := by field_simp; nlinarith [Real.sq_sqrt (norm_nonneg x)]
    have hge : Function.LeftInverse g e := by
      intro x
      by_cases hx : x = 0
      · simp [hx, e, g]
      · change (Real.sqrt ‖e x‖)⁻¹ • (‖x‖ • x) = x
        rw [he, Real.sqrt_sq (norm_nonneg x), smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    have heg : Function.RightInverse g e := by
      intro x
      by_cases hx : x = 0
      · simp [hx, e, g]
      · change ‖g x‖ • ((Real.sqrt ‖x‖)⁻¹ • x) = x
        rw [hg, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hx)).ne', one_smul]
    have ce : Continuous e := continuous_norm.smul continuous_id
    have cg : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x = 0
      · subst x
        rw [ContinuousAt, show g 0 = 0 by simp [g], tendsto_zero_iff_norm_tendsto_zero]
        have ht : Tendsto (fun y : P => Real.sqrt ‖y‖) (𝓝 0) (𝓝 (Real.sqrt ‖(0 : P)‖)) :=
          (Real.continuous_sqrt.comp (continuous_norm : Continuous (norm : P → ℝ))).continuousAt
        simpa only [hg, norm_zero, Real.sqrt_zero] using ht
      · have cs : Continuous (fun y : P => Real.sqrt ‖y‖) := Real.continuous_sqrt.comp continuous_norm
        exact (cs.continuousAt.inv₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hx)).ne').smul continuousAt_id
    have ed (x : P) (hx : x ≠ 0) : ContDiffAt ℝ ∞ e x := (contDiffAt_norm ℝ hx).smul contDiffAt_id
    refine ⟨e ⁻¹' U, e, g, hU.preimage ce, ?_, fun _ hx => hx, ?_, fun x _ => hge x, fun x _ => heg x, he0, ce.continuousOn, cg.continuousOn, ?_, ?_, ?_⟩
    · change e 0 ∈ U; rwa [he0]
    · intro x hx; change e (g x) ∈ U; rw [heg x]; exact hx
    · intro x hx; exact (ed x hx.2).contDiffWithinAt
    · intro x hx
      have hn : x ≠ 0 := hx.2
      exact ((((contDiffAt_norm ℝ hn).sqrt (norm_ne_zero_iff.2 hn)).inv (Real.sqrt_pos.2 (norm_pos_iff.2 hn)).ne').smul contDiffAt_id).contDiffWithinAt
    · intro x hx
      by_cases hz : x = 0
      · subst x
        apply ContDiffAt.contDiffWithinAt
        have hH' : ContDiffAt ℝ ∞ H (‖(0 : P)‖ ^ 2) := by simpa using hH
        have ha : ContDiffAt ℝ ∞ (fun x : P => H (‖x‖ ^ 2)) 0 := hH'.comp 0 (contDiff_norm_sq ℝ).contDiffAt
        apply ha.congr_of_eventuallyEq
        have ht : Tendsto e (𝓝 0) (𝓝 (e 0)) := ce.continuousAt
        have ht' : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [he0] using ht
        filter_upwards [ht'.eventually hloc] with y hy
        exact hy.trans (congrArg H (he y))
      · have hne : e x ≠ 0 := by intro h; exact hz (hge.injective (h.trans he0.symm))
        exact ((hs.contDiffAt ((hU.sdiff isClosed_singleton).mem_nhds ⟨hx,hne⟩)).comp x (ed x hz)).contDiffWithinAt
  · rintro ⟨V,φ,ψ,hV,hv,hm,_,hi,_,hp,cp,_,dp,_,hd⟩
    let w : P := EuclideanSpace.single 0 1
    have hw : w ≠ 0 := by
      intro hz
      have q := congrArg (fun z : P => z 0) hz
      simpa [w] using q
    let L : ℝ → P := fun t => t • w
    have iL : Function.Injective L := smul_left_injective ℝ hw
    have L0 : L 0 = 0 := by simp [L]
    have dL : ContDiff ℝ ∞ L := contDiff_id.smul contDiff_const
    have hevent : ∀ᶠ t in 𝓝 0, L t ∈ V := dL.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds (L0 ▸ hv))
    let γ : ℝ → P := φ ∘ L
    have hγ0 : γ 0 = 0 := by simp [γ, L0, hp]
    have hγcont : ContinuousAt γ 0 := (cp.continuousAt (hV.mem_nhds (L0 ▸ hv))).comp dL.continuous.continuousAt
    have hsγ : ContDiffAt ℝ ∞ (f ∘ γ) 0 := (hd.contDiffAt (hV.mem_nhds (L0 ▸ hv))).comp 0 dL.contDiffAt
    obtain ⟨K, s, hs0, hK⟩ := (hsγ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hevent.and hs0)
    have hsmall : Set.Icc (- (r/2)) (r/2) ⊆ Metric.ball (0 : ℝ) r := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨γ, r/2, by positivity, hγ0, hγcont, ?_, ?_, ?_, K, hK.mono (fun t ht => (hball t (hsmall ht)).2)⟩
    · intro a ha b hb hab
      exact iL (hi.injOn (hball a (hsmall ha)).1 (hball b (hsmall hb)).1 hab)
    · intro t ht
      exact hm (hball t (hsmall ht)).1
    · intro t ht
      have htV := (hball t (hsmall ⟨ht.1.1.le, ht.1.2.le⟩)).1
      have hn : L t ≠ 0 := by intro hz; exact ht.2 (iL (hz.trans L0.symm))
      exact ((dp.contDiffAt ((hV.sdiff isClosed_singleton).mem_nhds ⟨htV, hn⟩)).comp t dL.contDiffAt).contDiffWithinAt
