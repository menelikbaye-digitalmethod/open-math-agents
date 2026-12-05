import OMAStatements.S_mo_480241

open MeasureTheory Metric

namespace OMA.P_mo_480241

open OMA.S_mo_480241

private theorem two_le_top : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  calc (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 :=
        add_le_add_right
          ((ENat.one_le_iff_ne_zero_withTop (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).mpr (by simp)) 1
    _ = ((⊤ : ℕ∞) : WithTop ℕ∞) := ENat.coe_top_add_one

private theorem a_bounds {n : ℕ} (a : E n → ℝ)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (ball 0 1))
    (ha_nonneg : ∀ x ∈ ball (0 : E n) 1, 0 ≤ a x) (ha0 : a 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E n, ‖x‖ ≤ 1/2 →
      |a x| ≤ K * ‖x‖ ^ 2 ∧ ‖fderiv ℝ a x‖ ≤ K * ‖x‖ := by
  have hball : IsOpen (ball (0 : E n) 1) := isOpen_ball
  have hsub : closedBall (0 : E n) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have ha1 : ContDiffOn ℝ 1 (fderiv ℝ a) (ball 0 1) := ha.fderiv_of_isOpen hball two_le_top
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E n) (1/2)).exists_bound_of_continuousOn
    ((ha1.continuousOn_fderiv_of_isOpen hball le_rfl).mono hsub)
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 (mem_closedBall_self (by norm_num)))
  have hda : ∀ y ∈ closedBall (0 : E n) (1/2), DifferentiableAt ℝ (fderiv ℝ a) y :=
    fun y hy => ((ha1.differentiableOn one_ne_zero) y (hsub hy)).differentiableAt
      (hball.mem_nhds (hsub hy))
  have haa : ∀ y ∈ ball (0 : E n) 1, DifferentiableAt ℝ a y := fun y hy =>
    ((ha.differentiableOn (by simp)) y hy).differentiableAt (hball.mem_nhds hy)
  have hmin : IsLocalMin a 0 := by
    filter_upwards [ball_mem_nhds (0 : E n) one_pos] with y hy
    rw [ha0]; exact ha_nonneg y hy
  have hfa0 : fderiv ℝ a 0 = 0 := hmin.fderiv_eq_zero
  have hgrad : ∀ x ∈ closedBall (0 : E n) (1/2), ‖fderiv ℝ a x‖ ≤ K * ‖x‖ := by
    intro x hx
    have := (convex_closedBall (0 : E n) (1/2)).norm_image_sub_le_of_norm_fderiv_le hda hK
      (mem_closedBall_self (by norm_num)) hx
    simpa [hfa0] using this
  refine ⟨K, hK0, fun x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : E n) (1/2) := mem_closedBall_zero_iff.mpr hx
  refine ⟨?_, hgrad x hx'⟩
  have hs : closedBall (0 : E n) ‖x‖ ⊆ closedBall 0 (1/2) := closedBall_subset_closedBall hx
  have := (convex_closedBall (0 : E n) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (f := a) (C := K * ‖x‖) (fun y hy => haa y (hsub (hs hy)))
    (fun y hy => (hgrad y (hs hy)).trans (by
      have : ‖y‖ ≤ ‖x‖ := mem_closedBall_zero_iff.mp hy
      exact mul_le_mul_of_nonneg_left this hK0))
    (mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [ha0, sub_zero, Real.norm_eq_abs] at this
  calc |a x| ≤ K * ‖x‖ * ‖x‖ := by simpa using this
    _ = K * ‖x‖ ^ 2 := by ring

private theorem bump_facts {n : ℕ} :
    ∃ f : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, 1/2 < ‖z‖ → f z = 0) ∧
      (∀ z, 1/2 < ‖z‖ → fderiv ℝ f z = 0) ∧ f 0 = 1 ∧ HasCompactSupport f := by
  let φ : ContDiffBump (0 : E n) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hts : tsupport φ = closedBall (0 : E n) (1/2) := φ.tsupport_eq
  refine ⟨φ, φ.contDiff, ?_, ?_, ?_, φ.hasCompactSupport⟩
  · intro z hz
    by_contra h
    have h1 : z ∈ tsupport φ := subset_tsupport _ h
    rw [hts, mem_closedBall_zero_iff] at h1
    linarith
  · intro z hz
    by_contra h
    have h1 : z ∈ tsupport φ := support_fderiv_subset ℝ h
    rw [hts, mem_closedBall_zero_iff] at h1
    linarith
  · exact φ.one_of_mem_closedBall (by simp; norm_num)

private theorem grad_pos {n : ℕ} (hn : 0 < n) (f : E n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (h0 : f 0 = 1) (hout : ∀ z, 1/2 < ‖z‖ → f z = 0) :
    0 < ∫ y, ‖fderiv ℝ f y‖ ^ 2 := by
  have hcont : Continuous (fun y => ‖fderiv ℝ f y‖ ^ 2) :=
    ((hf.continuous_fderiv (by simp)).norm).pow 2
  have hcs : HasCompactSupport (fun y => ‖fderiv ℝ f y‖ ^ 2) :=
    (hfc.fderiv (𝕜 := ℝ)).comp_left (g := fun v => ‖v‖ ^ 2) (by simp)
  have hint : Integrable (fun y => ‖fderiv ℝ f y‖ ^ 2) :=
    hcont.integrable_of_hasCompactSupport hcs
  rw [integral_pos_iff_support_of_nonneg (fun y => by positivity) hint]
  apply IsOpen.measure_pos
  · exact isOpen_ne_fun hcont continuous_const
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hz : ∀ y, fderiv ℝ f y = 0 := by
      intro y
      have : y ∉ Function.support (fun y => ‖fderiv ℝ f y‖ ^ 2) := by rw [hne]; simp
      simpa using this
    have hconst := is_const_of_fderiv_eq_zero (hf.differentiable (by simp)) hz
    let v : E n := EuclideanSpace.single ⟨0, hn⟩ 1
    have hv : ‖v‖ = 1 := by simp [v]
    have := hconst v 0
    rw [h0, hout v (by rw [hv]; norm_num)] at this
    norm_num at this

private theorem main' (n : ℕ) (hn : 0 < n) (a : E n → ℝ)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (ball 0 1))
    (ha_nonneg : ∀ x ∈ ball (0 : E n) 1, 0 ≤ a x)
    (ha0 : a 0 = 0) :
    ¬ ∃ C : ℝ, ∀ u : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        tsupport u ⊆ ball 0 1 →
        sobolevSq u ≤ C * ((∫ x, L a u x ^ 2) + ∫ x, u x ^ 2) := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK0, hK⟩ := a_bounds a ha ha_nonneg ha0
  obtain ⟨f, hf, hfout, hdfout, hf0, hfc⟩ := bump_facts (n := n)
  have hG := grad_pos hn f hf hfc hf0 hfout
  have hball : IsOpen (ball (0 : E n) 1) := isOpen_ball
  have haa : ∀ y ∈ ball (0 : E n) 1, DifferentiableAt ℝ a y := fun y hy =>
    ((ha.differentiableOn (by simp)) y hy).differentiableAt (hball.mem_nhds hy)
  have hf2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right two_le_top
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hddf : Differentiable ℝ (fderiv ℝ f) := hf2.differentiable (by simp)
  obtain ⟨B1, hB1⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hfc.fderiv (𝕜 := ℝ))
  obtain ⟨B2, hB2⟩ := (hf2.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hfc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hB1' : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have hB2' : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = n * (K * B2 + K * B1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : E n → ℝ,
      g = Set.indicator (closedBall (0 : E n) 1) (fun _ => M0 ^ 2) := ⟨_, rfl⟩
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    rw [hg]; exact Set.indicator_nonneg (fun _ _ => sq_nonneg M0) y
  have hgi : Integrable g := by
    rw [hg]
    exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  obtain ⟨G, hGdef⟩ : ∃ G, G = ∫ y, ‖fderiv ℝ f y‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∫ y, g y := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = ∫ y, f y ^ 2 := ⟨_, rfl⟩
  rw [← hGdef] at hG
  have hV : 0 ≤ V := by rw [hVdef]; exact integral_nonneg hg0
  have hP : 0 ≤ P := by rw [hPdef]; exact integral_nonneg (fun y => sq_nonneg _)
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hscale : ∀ (t : ℝ), 0 < t → ∀ y : E n, ‖t⁻¹ • y‖ = t⁻¹ * ‖y‖ := by
    intro t ht y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (t⁻¹) ^ 2 * (t ^ n * G) ≤ max C 0 * (t ^ n * V + t ^ n * P) := by
    intro t ht ht1
    have htne : t ≠ 0 := ht.ne'
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    obtain ⟨u, hu⟩ : ∃ u : E n → ℝ, u = fun x => f (t⁻¹ • x) := ⟨_, rfl⟩
    have h1 : ∀ x : E n, HasFDerivAt (fun x : E n => t⁻¹ • x)
        (t⁻¹ • ContinuousLinearMap.id ℝ (E n)) x := fun x =>
      (hasFDerivAt_id x).const_smul t⁻¹
    have hDu : ∀ x, HasFDerivAt u (t⁻¹ • fderiv ℝ f (t⁻¹ • x)) x := by
      intro x
      have := (hdf (t⁻¹ • x)).hasFDerivAt.comp x (h1 x)
      rw [hu]
      exact this.congr_fderiv (by ext v; simp)
    have hfu : ∀ x, fderiv ℝ u x = t⁻¹ • fderiv ℝ f (t⁻¹ • x) := fun x => (hDu x).fderiv
    have hfar : ∀ x : E n, t / 2 < ‖x‖ → 1/2 < ‖t⁻¹ • x‖ := by
      intro x hx
      rw [hscale t ht]
      have := mul_lt_mul_of_pos_left hx htinv
      have e : t⁻¹ * (t / 2) = 1/2 := by rw [← mul_div_assoc, inv_mul_cancel₀ htne]
      linarith
    have hu_out : ∀ x : E n, t / 2 < ‖x‖ → u x = 0 := by
      intro x hx
      rw [hu]
      exact hfout _ (hfar x hx)
    have hu_supp : Function.support u ⊆ closedBall 0 (t/2) := by
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hx (hu_out x (lt_of_not_ge h))
    have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := by
      rw [hu]; exact hf.comp (contDiff_const_smul t⁻¹)
    have hu_cs : HasCompactSupport u :=
      HasCompactSupport.intro (isCompact_closedBall 0 (t/2)) (fun x hx => by
        by_contra h; exact hx (hu_supp h))
    have hu_ts : tsupport u ⊆ ball 0 1 :=
      (closure_minimal hu_supp isClosed_closedBall).trans (closedBall_subset_ball (by linarith))
    have hmain := hC u hu_smooth hu_cs hu_ts
    have hgrad : ∫ x, ‖fderiv ℝ u x‖ ^ 2 = (t⁻¹) ^ 2 * (t ^ n * G) := by
      simp_rw [hfu, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos htinv]
      rw [integral_const_mul]
      have := Measure.integral_comp_inv_smul_of_nonneg volume
        (fun y => ‖fderiv ℝ f y‖ ^ 2) ht.le
      rw [this, ← hGdef]
      simp
    have hlow : (t⁻¹) ^ 2 * (t ^ n * G) ≤ sobolevSq u := by
      unfold sobolevSq
      rw [hgrad]
      have h1 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
      have h2 : 0 ≤ ∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 :=
        integral_nonneg (fun _ => sq_nonneg _)
      linarith
    have hu2 : ∫ x, u x ^ 2 = t ^ n * P := by
      have := Measure.integral_comp_inv_smul_of_nonneg volume (fun y => f y ^ 2) ht.le
      simp only [hu]
      rw [this, ← hPdef]
      simp
    have hLpt : ∀ x, L a u x ^ 2 ≤ g (t⁻¹ • x) := by
      intro x
      by_cases hx : ‖x‖ ≤ t / 2
      · have hxin : t⁻¹ • x ∈ closedBall (0 : E n) 1 := by
          rw [mem_closedBall_zero_iff, hscale t ht, inv_mul_le_iff₀ ht]
          linarith
        have hgx : g (t⁻¹ • x) = M0 ^ 2 := by
          rw [hg]; exact Set.indicator_of_mem hxin _
        rw [hgx]
        have hxt : ‖x‖ ≤ t := by linarith
        have hxh : ‖x‖ ≤ 1/2 := by linarith
        have hxball : x ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr (by linarith)
        obtain ⟨hax, hdax⟩ := hK x hxh
        have hα : |a x| ≤ K * t ^ 2 :=
          hax.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxt 2) hK0)
        have hterm : ∀ i : Fin n,
            |fderiv ℝ (fun y => a y * fderiv ℝ u y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)| ≤ K * B2 + K * B1 := by
          intro i
          set ei : E n := EuclideanSpace.single i (1 : ℝ) with hei
          have hnei : ‖ei‖ = 1 := by simp [hei]
          have hfun : (fun y => a y * fderiv ℝ u y ei) =
              fun y => a y * (t⁻¹ * fderiv ℝ f (t⁻¹ • y) ei) := by
            funext y; rw [hfu y]; simp
          rw [hfun]
          have hc : HasFDerivAt (fun y => fderiv ℝ f (t⁻¹ • y))
              ((fderiv ℝ (fderiv ℝ f) (t⁻¹ • x)).comp
                (t⁻¹ • ContinuousLinearMap.id ℝ (E n))) x :=
            (hddf (t⁻¹ • x)).hasFDerivAt.comp x (h1 x)
          have hci := (hc.clm_apply (hasFDerivAt_const ei x)).const_mul t⁻¹
          have hP := (haa x hxball).hasFDerivAt.mul hci
          have hval : fderiv ℝ (fun y => a y * (t⁻¹ * fderiv ℝ f (t⁻¹ • y) ei)) x ei =
              a x * (t⁻¹ * (t⁻¹ * fderiv ℝ (fderiv ℝ f) (t⁻¹ • x) ei ei)) +
                t⁻¹ * fderiv ℝ f (t⁻¹ • x) ei * fderiv ℝ a x ei := by
            rw [show (fun y => a y * (t⁻¹ * fderiv ℝ f (t⁻¹ • y) ei)) =
              a * (fun y => t⁻¹ * fderiv ℝ f (t⁻¹ • y) ei) from rfl, hP.fderiv]
            simp
          rw [hval]
          have hβ : |fderiv ℝ (fderiv ℝ f) (t⁻¹ • x) ei ei| ≤ B2 := by
            have := (fderiv ℝ (fderiv ℝ f) (t⁻¹ • x)).le_opNorm₂ ei ei
            rw [Real.norm_eq_abs, hnei, mul_one, mul_one] at this
            exact this.trans (hB2 _)
          have hγ : |fderiv ℝ f (t⁻¹ • x) ei| ≤ B1 := by
            have := (fderiv ℝ f (t⁻¹ • x)).le_opNorm ei
            rw [Real.norm_eq_abs, hnei, mul_one] at this
            exact this.trans (hB1 _)
          have hδ : |fderiv ℝ a x ei| ≤ K * t := by
            have := (fderiv ℝ a x).le_opNorm ei
            rw [Real.norm_eq_abs, hnei, mul_one] at this
            exact this.trans (hdax.trans (mul_le_mul_of_nonneg_left hxt hK0))
          have e1 : |a x * (t⁻¹ * (t⁻¹ * fderiv ℝ (fderiv ℝ f) (t⁻¹ • x) ei ei))| ≤ K * B2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos htinv]
            calc |a x| * (t⁻¹ * (t⁻¹ * |fderiv ℝ (fderiv ℝ f) (t⁻¹ • x) ei ei|))
                ≤ (K * t ^ 2) * (t⁻¹ * (t⁻¹ * B2)) :=
                  mul_le_mul hα (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hβ htinv.le) htinv.le)
                    (mul_nonneg htinv.le (mul_nonneg htinv.le (abs_nonneg _)))
                    (mul_nonneg hK0 (sq_nonneg t))
              _ = K * B2 * (t * t⁻¹) ^ 2 := by ring
              _ = K * B2 := by rw [mul_inv_cancel₀ htne]; ring
          have e2 : |t⁻¹ * fderiv ℝ f (t⁻¹ • x) ei * fderiv ℝ a x ei| ≤ K * B1 := by
            rw [abs_mul, abs_mul, abs_of_pos htinv]
            calc t⁻¹ * |fderiv ℝ f (t⁻¹ • x) ei| * |fderiv ℝ a x ei|
                ≤ t⁻¹ * B1 * (K * t) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hγ htinv.le) hδ (abs_nonneg _)
                    (mul_nonneg htinv.le hB1')
              _ = K * B1 * (t * t⁻¹) := by ring
              _ = K * B1 := by rw [mul_inv_cancel₀ htne]; ring
          exact (abs_add_le _ _).trans (add_le_add e1 e2)
        have hLabs : |L a u x| ≤ M0 := by
          unfold L
          rw [abs_neg, hM0]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc L a u x ^ 2 = |L a u x| ^ 2 := (sq_abs _).symm
          _ ≤ M0 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hLabs 2
      · replace hx : t / 2 < ‖x‖ := lt_of_not_ge hx
        have hL0 : L a u x = 0 := by
          unfold L
          rw [neg_eq_zero]
          apply Finset.sum_eq_zero
          intro i _
          have hev : (fun y => a y * fderiv ℝ u y (EuclideanSpace.single i 1)) =ᶠ[nhds x]
              fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
            rw [hfu y, hdfout _ (hfar y hy)]
            simp
          rw [hev.fderiv_eq]
          simp
        rw [hL0]
        simpa using hg0 (t⁻¹ • x)
    have hLint : ∫ x, L a u x ^ 2 ≤ t ^ n * V := by
      have hgi' : Integrable (fun x => g (t⁻¹ • x)) := hgi.comp_smul (inv_ne_zero htne)
      calc ∫ x, L a u x ^ 2 ≤ ∫ x, g (t⁻¹ • x) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hgi'
              (Filter.Eventually.of_forall hLpt)
        _ = t ^ n * V := by
            rw [Measure.integral_comp_inv_smul_of_nonneg volume g ht.le, ← hVdef]
            simp
    have hL0 : 0 ≤ ∫ x, L a u x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    have hu0 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    calc (t⁻¹) ^ 2 * (t ^ n * G) ≤ sobolevSq u := hlow
      _ ≤ C * ((∫ x, L a u x ^ 2) + ∫ x, u x ^ 2) := hmain
      _ ≤ max C 0 * ((∫ x, L a u x ^ 2) + ∫ x, u x ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max C 0 * (t ^ n * V + t ^ n * P) := by
          rw [hu2]; exact mul_le_mul_of_nonneg_left (by linarith) hC'
  obtain ⟨D, hDdef⟩ : ∃ D, D = max C 0 * (V + P) + 1 := ⟨_, rfl⟩
  have hVP : 0 ≤ max C 0 * (V + P) := mul_nonneg hC' (by linarith)
  have hD : 0 < D := by rw [hDdef]; linarith
  obtain ⟨t, htdef⟩ : ∃ t, t = min 1 (G / D) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; exact lt_min one_pos (div_pos hG hD)
  have ht1 : t ≤ 1 := by rw [htdef]; exact min_le_left _ _
  have htG : t ≤ G / D := by rw [htdef]; exact min_le_right _ _
  have h := key t ht ht1
  have htn : 0 < t ^ n := pow_pos ht n
  have h1 : (t⁻¹) ^ 2 * G ≤ max C 0 * (V + P) := by
    have : t ^ n * ((t⁻¹) ^ 2 * G) ≤ t ^ n * (max C 0 * (V + P)) := by
      calc t ^ n * ((t⁻¹) ^ 2 * G) = (t⁻¹) ^ 2 * (t ^ n * G) := by ring
        _ ≤ max C 0 * (t ^ n * V + t ^ n * P) := h
        _ = t ^ n * (max C 0 * (V + P)) := by ring
    exact le_of_mul_le_mul_left this htn
  have h2 : G ≤ t ^ 2 * (max C 0 * (V + P)) := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    have e : t ^ 2 * ((t⁻¹) ^ 2 * G) = G := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
    linarith
  have h3 : t ^ 2 ≤ t := by nlinarith
  have h4 : t * D ≤ G := (le_div_iff₀ hD).mp htG
  have h5 : t ^ 2 * D ≤ G := (mul_le_mul_of_nonneg_right h3 hD.le).trans h4
  have h6 : t ^ 2 * D = t ^ 2 * (max C 0 * (V + P)) + t ^ 2 := by rw [hDdef]; ring
  have h7 : 0 < t ^ 2 := by positivity
  linarith

end OMA.P_mo_480241

open OMA.P_mo_480241 in
theorem OMA.solution : type_of% @OMA.S_mo_480241.main :=
  fun n hn a ha ha_nonneg ha0 _ => main' n hn a ha ha_nonneg ha0
