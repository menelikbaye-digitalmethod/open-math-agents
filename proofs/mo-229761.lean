import OMAStatements.S_mo_229761

namespace C3Axes

open Filter Set OMA.S_mo_229761
open scoped Topology ContDiff

noncomputable def a (t : ℝ) := expNegInvGlue t + expNegInvGlue (-t)

noncomputable def b (t : ℝ) := expNegInvGlue t - expNegInvGlue (-t)

lemma a_smooth : ContDiff ℝ ∞ a :=
  expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_id.neg))

lemma b_smooth : ContDiff ℝ ∞ b :=
  expNegInvGlue.contDiff.sub (expNegInvGlue.contDiff.comp (contDiff_id.neg))

lemma a_pos (t : ℝ) (ht : t ≠ 0) : 0 < a t := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (neg_pos.mpr hn))
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos hp) (expNegInvGlue.nonneg _)

lemma b_pos_arg {t : ℝ} (ht : 0 < t) : b t = a t := by
  simp [a, b, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr ht.le)]

lemma b_neg_arg {t : ℝ} (ht : t < 0) : b t = -a t := by
  simp [a, b, expNegInvGlue.zero_of_nonpos ht.le]

lemma sq_eq (t : ℝ) : a t ^ 2 = b t ^ 2 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [b_neg_arg h]
  · simp [a, b, expNegInvGlue.zero]
  · rw [b_pos_arg h]

lemma noScalarExtension (F : ℝ × ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (h₁ : ∀ x t, F (x, 0, t) = (x - a t) ^ 2)
    (h₂ : ∀ y t, F (0, y, t) = (y - b t) ^ 2)
    (hNN : ∀ᶠ z in 𝓝 0, 0 ≤ F z) : False := by
  let G : ℝ × ℝ → ℝ := fun p => fderiv ℝ F (p.1, 0, p.2) (0, 1, 0)
  have hG : ContDiff ℝ 1 G := by
    let e : (ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
      fun p => ((p.1, 0, p.2), (0, 1, 0))
    have he : ContDiff ℝ 1 e := by dsimp [e]; fun_prop
    have horder : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    exact (hF.contDiff_fderiv_apply horder).comp he
  let D : ℝ × ℝ → ℝ := fun p => fderiv ℝ G p (1, 0)
  have hD : Continuous D :=
    (hG.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hGy (x t : ℝ) : HasDerivAt (fun y => F (x, y, t)) (G (x, t)) 0 := by
    apply (hF.differentiable (by simp) (x, 0, t)).hasFDerivAt.comp_hasDerivAt 0
    simpa using (hasDerivAt_const 0 x).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))
  have hDx (x t : ℝ) : HasDerivAt (fun s => G (s, t)) (D (x, t)) x := by
    have hline : HasDerivAt (fun s => (s, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact (hG.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt x hline
  have hG0 (t : ℝ) : G (0, t) = -2 * b t := by
    have hd : HasDerivAt (fun y => (y - b t)^2) (-2 * b t) 0 := by
      simpa [mul_neg, neg_mul] using! ((hasDerivAt_id (0 : ℝ)).sub_const (b t)).fun_pow 2
    have heq : (fun y => F (0, y, t)) = fun y => (y - b t) ^ 2 := funext (fun y => h₂ y t)
    exact (hGy 0 t).unique (heq ▸ hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hNN
  obtain ⟨η, hη, hclose⟩ := (Metric.continuousAt_iff.mp (hD.continuousAt (x := 0))) 1 zero_lt_one
  let ρ := min δ η
  have hρ : 0 < ρ := lt_min hδ hη
  have hGzero (t : ℝ) (hAt : a t < ρ) (ht : |t| < ρ) (ha : 0 ≤ a t) :
      G (a t, t) = 0 := by
    have hFz : F (a t, 0, t) = 0 := by rw [h₁]; simp
    have hMin : IsLocalMin (fun y : ℝ => F (a t, y, t)) 0 := by
      apply Metric.eventually_nhds_iff_ball.mpr
      refine ⟨δ, hδ, fun y hy => ?_⟩
      change F (a t, 0, t) ≤ F (a t, y, t)
      rw [hFz]
      apply hball
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        max_lt_iff, abs_of_nonneg ha] at hy ⊢
      exact ⟨hAt.trans_le (min_le_left _ _), hy, ht.trans_le (min_le_left _ _)⟩
    exact (hGy (a t) t).deriv.symm.trans hMin.deriv_eq_zero
  have hconstraint (t : ℝ) (ht0 : t ≠ 0) (hAt : a t < ρ) (ht : |t| < ρ) :
      |(2 * b t / a t) - D 0| < 1 := by
    have hpos := a_pos t ht0
    obtain ⟨s, hs, hEq⟩ := exists_deriv_eq_slope (fun x => G (x, t)) hpos
      (fun x _ => (hDx x t).continuousAt.continuousWithinAt)
      (fun x _ => (hDx x t).differentiableAt.differentiableWithinAt)
    rw [(hDx s t).deriv, hGzero t hAt ht hpos.le, hG0 t, sub_zero, neg_mul, sub_neg_eq_add, zero_add] at hEq
    rw [← hEq, ← Real.dist_eq]
    apply hclose
    simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff,
      abs_of_pos hs.1]
    exact ⟨(hs.2.trans hAt).trans_le (min_le_right _ _), ht.trans_le (min_le_right _ _)⟩
  have ha0 : a 0 = 0 := by simp [a, expNegInvGlue.zero]
  obtain ⟨ε, hε, hsmall⟩ := (Metric.continuousAt_iff.mp (a_smooth.continuous.continuousAt (x := 0))) ρ hρ
  let u : ℝ := min ε ρ / 2
  have hu : 0 < u := half_pos (lt_min hε hρ)
  have huε : u < ε := (half_lt_self (lt_min hε hρ)).trans_le (min_le_left _ _)
  have huρ : u < ρ := (half_lt_self (lt_min hε hρ)).trans_le (min_le_right _ _)
  have hAu : a u < ρ := by
    simpa [ha0, Real.dist_eq, abs_of_pos hu, abs_of_pos (a_pos u hu.ne')] using
      (hsmall (x := u) (by simpa [Real.dist_eq, abs_of_pos hu] using huε))
  have hAneg : a (-u) < ρ := by
    simpa [ha0, Real.dist_eq, abs_of_pos (a_pos (-u) (neg_ne_zero.mpr hu.ne'))] using
      (hsmall (x := -u) (by simpa [Real.dist_eq, abs_of_pos hu] using huε))
  have hpos := hconstraint u hu.ne' hAu (by simpa [abs_of_pos hu] using huρ)
  have hneg := hconstraint (-u) (neg_ne_zero.mpr hu.ne') hAneg
    (by simpa [abs_of_pos hu] using huρ)
  rw [b_pos_arg hu, mul_div_cancel_right₀ _ (a_pos u hu.ne').ne'] at hpos
  rw [b_neg_arg (neg_neg_of_pos hu), mul_neg, neg_div,
    mul_div_cancel_right₀ _ (a_pos (-u) (neg_ne_zero.mpr hu.ne')).ne'] at hneg
  exact (by linarith [(abs_lt.mp hpos).2, (abs_lt.mp hpos).1,
    (abs_lt.mp hneg).2, (abs_lt.mp hneg).1] : False)

lemma noNonnegativeExtension : ¬ ExtensionClaim true := by
  intro h
  let f₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun p => (p.1 0 - a (p.2 0)) ^ 2
  let f₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun p => (p.1 0 - b (p.2 0)) ^ 2
  have hall : orthant (fun _ : Fin 1 => false) = Set.univ := by ext; simp [orthant]
  have hs₁ : ContDiff ℝ ∞ f₁ := by
    dsimp [f₁]
    exact ((contDiff_apply ℝ ℝ 0).comp contDiff_fst |>.sub
      (a_smooth.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd))).pow 2
  have hs₂ : ContDiff ℝ ∞ f₂ := by
    dsimp [f₂]
    exact ((contDiff_apply ℝ ℝ 0).comp contDiff_fst |>.sub
      (b_smooth.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd))).pow 2
  obtain ⟨F, hF, haxes, hnonneg⟩ := h 1 1 1 (fun _ => false) (fun _ => false) (fun _ => false)
    f₁ f₂ (by decide) (by decide) (by decide) hs₁.contDiffOn hs₂.contDiffOn (fun t _ => by simpa [f₁, f₂] using sq_eq (t 0))
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ => sq_nonneg _)
  let lift : ℝ × ℝ × ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    fun p => (fun _ => p.1, fun _ => p.2.1, fun _ => p.2.2)
  have hlift : ContDiff ℝ ∞ lift := by
    apply ContDiff.prodMk
    · exact contDiff_pi.mpr fun _ => contDiff_fst
    · exact (contDiff_pi.mpr fun _ => contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_pi.mpr fun _ => contDiff_snd.comp contDiff_snd)
  have hFs : ContDiff ℝ ∞ F := contDiffOn_univ.mp (by simpa [hall, Set.univ_prod_univ] using hF)
  have hNN := hnonneg rfl
  simp only [hall, Set.univ_prod_univ, nhdsWithin_univ] at hNN
  apply noScalarExtension (F ∘ lift) (hFs.comp hlift)
  · intro x t
    exact haxes.1 (fun _ => x) (by simp [hall]) (fun _ => t) (by simp [hall])
  · intro y t
    exact haxes.2 (fun _ => y) (by simp [hall]) (fun _ => t) (by simp [hall])
  · have hlim : Tendsto lift (𝓝 0) (𝓝 0) :=
      hlift.continuous.continuousAt (x := 0)
    exact hlim.eventually hNN

end C3Axes

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229761.main) := by
  intro h
  exact C3Axes.noNonnegativeExtension h.2
