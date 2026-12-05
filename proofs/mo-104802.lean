import OMAStatements.S_mo_104802

private lemma contDiff_two_facts {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) := by
  have hf' : ContDiff ℝ ((1 : ℕ∞) + 1) f :=
    (show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1 : WithTop ℕ∞) from by norm_num) ▸ hf
  have h1 := contDiff_succ_iff_deriv.mp hf'
  have hd' : ContDiff ℝ ((0 : ℕ∞) + 1) (deriv f) :=
    (show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) + 1 : WithTop ℕ∞) from by norm_num) ▸ h1.2.2
  have h2 := contDiff_succ_iff_deriv.mp hd'
  exact ⟨h1.1, h2.1, hf.continuous, h1.2.2.continuous, contDiff_zero.mp h2.2.2⟩

private lemma ibp_interval (a b : ℝ) (g v : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g) (hv : ContDiff ℝ 2 v)
    (hva : v a = 0) (hvb : v b = 0) (hdva : deriv v a = 0) (hdvb : deriv v b = 0) :
    (∫ x in a..b, g x * (v x - deriv (deriv v) x)) =
      ∫ x in a..b, (g x - deriv (deriv g) x) * v x := by
  rcases contDiff_two_facts hg with ⟨hg1, hg2, hgc0, hgc1, hgc2⟩
  rcases contDiff_two_facts hv with ⟨hv1, hv2, hvc0, hvc1, hvc2⟩
  have hibp1 : ∫ x in a..b, g x * deriv (deriv v) x =
      g b * deriv v b - g a * deriv v a - ∫ x in a..b, deriv g x * deriv v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hg1.differentiableAt.hasDerivAt)
      (fun x _ => hv2.differentiableAt.hasDerivAt)
      (hgc1.intervalIntegrable a b) (hvc2.intervalIntegrable a b)
  have hibp2 : ∫ x in a..b, deriv g x * deriv v x =
      deriv g b * v b - deriv g a * v a - ∫ x in a..b, deriv (deriv g) x * v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hg2.differentiableAt.hasDerivAt)
      (fun x _ => hv1.differentiableAt.hasDerivAt)
      (hgc2.intervalIntegrable a b) (hvc1.intervalIntegrable a b)
  rw [hdva, hdvb, mul_zero, mul_zero, sub_self, zero_sub] at hibp1
  rw [hva, hvb, mul_zero, mul_zero, sub_self, zero_sub] at hibp2
  have hdd : ∫ x in a..b, g x * deriv (deriv v) x = ∫ x in a..b, deriv (deriv g) x * v x := by
    linarith
  have hL : ∫ x in a..b, g x * (v x - deriv (deriv v) x) =
      (∫ x in a..b, g x * v x) - ∫ x in a..b, g x * deriv (deriv v) x := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub
      ((hgc0.mul hvc0).intervalIntegrable a b) ((hgc0.mul hvc2).intervalIntegrable a b)
  have hR : ∫ x in a..b, (g x - deriv (deriv g) x) * v x =
      (∫ x in a..b, g x * v x) - ∫ x in a..b, deriv (deriv g) x * v x := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub
      ((hgc0.mul hvc0).intervalIntegrable a b) ((hgc2.mul hvc0).intervalIntegrable a b)
  linarith

private lemma second_deriv_pert (u v : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (t : ℝ) :
    (fun x => (u x + t * v x) - deriv (deriv (fun y => u y + t * v y)) x) =
      fun x => (u x - deriv (deriv u) x) + t * (v x - deriv (deriv v) x) := by
  rcases contDiff_two_facts hu with ⟨hu1, hu2, _, _, _⟩
  rcases contDiff_two_facts hv with ⟨hv1, hv2, _, _, _⟩
  have hd1 : deriv (fun y => u y + t * v y) = fun y => deriv u y + t * deriv v y := by
    funext y
    exact (hu1.differentiableAt.hasDerivAt.add
      (hv1.differentiableAt.hasDerivAt.const_mul t)).deriv
  have hd2 : deriv (fun y => deriv u y + t * deriv v y) =
      fun y => deriv (deriv u) y + t * deriv (deriv v) y := by
    funext y
    exact (hu2.differentiableAt.hasDerivAt.add
      (hv2.differentiableAt.hasDerivAt.const_mul t)).deriv
  funext x
  rw [hd1, hd2]
  ring

private lemma compact_support_bounds {v : ℝ → ℝ} (hv_supp : HasCompactSupport v) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, r - 1 / 2 ≤ |x| → v =ᶠ[nhds x] 0 := by
  obtain ⟨R, hR⟩ := hv_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0 + 1, by positivity, fun x hx => ?_⟩
  have hnot : ∀ y : ℝ, |y| > max R 0 → v y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hy_mem
    have := hR hy_mem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith [le_max_left R 0]
  have hx_gt : max R 0 < |x| := by linarith
  have hnbhd : {y : ℝ | max R 0 < |y|} ∈ nhds x :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hx_gt
  exact Filter.eventually_of_mem hnbhd hnot

private lemma compact_support_second_deriv_vanish {v : ℝ → ℝ} (hv_supp : HasCompactSupport v) :
    ∃ a b : ℝ, a ≤ b ∧ v a = 0 ∧ v b = 0 ∧ deriv v a = 0 ∧ deriv v b = 0 ∧
      (∀ x ∉ Set.Ioc a b, v x = 0 ∧ deriv (deriv v) x = 0) ∧
      HasCompactSupport (fun x => v x - deriv (deriv v) x) := by
  obtain ⟨r, hr, hvan⟩ := compact_support_bounds hv_supp
  refine ⟨-r, r, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hvan (-r) (by rw [abs_neg, abs_of_pos hr]; linarith)).eq_of_nhds
  · exact (hvan r (by rw [abs_of_pos hr]; linarith)).eq_of_nhds
  · simpa using (hvan (-r) (by rw [abs_neg, abs_of_pos hr]; linarith)).deriv_eq
  · simpa using (hvan r (by rw [abs_of_pos hr]; linarith)).deriv_eq
  · intro x hx
    have hab : r ≤ |x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hxa | hbx
      · linarith [neg_le_abs x]
      · exact le_trans (le_of_lt hbx) (le_abs_self x)
    have hev : v =ᶠ[nhds x] 0 := hvan x (by linarith)
    have hnb : {y : ℝ | r - 1 / 2 < |y|} ∈ nhds x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds (show r - 1 / 2 < |x| by linarith)
    have hdev : deriv v =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem hnb fun y hy => by simpa using (hvan y (le_of_lt hy)).deriv_eq
    exact ⟨hev.eq_of_nhds, by simpa using hdev.deriv_eq⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    have hle : r ≤ |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx_not
      rcases hx_not with hxa | hbx
      · linarith [neg_le_abs x]
      · exact le_trans (le_of_lt hbx) (le_abs_self x)
    have hev : v =ᶠ[nhds x] 0 := hvan x (by linarith)
    have hnb : {y : ℝ | r - 1 / 2 < |y|} ∈ nhds x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds (show r - 1 / 2 < |x| by linarith)
    have hdev : deriv v =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem hnb fun y hy => by simpa using (hvan y (le_of_lt hy)).deriv_eq
    have hvx : v x = 0 := hev.eq_of_nhds
    have hdvx : deriv (deriv v) x = 0 := by simpa using hdev.deriv_eq
    exact hx (by simp [hvx, hdvx])

theorem OMA.solution : type_of% @OMA.S_mo_104802.main := by
  have h1 : ∀ (a b : ℝ), a ≤ b → ∀ (g v : ℝ → ℝ),
      ContDiff ℝ 2 g → ContDiff ℝ 2 v →
      v a = 0 → v b = 0 → deriv v a = 0 → deriv v b = 0 →
      (∫ x in a..b, g x * (v x - deriv (deriv v) x)) =
        ∫ x in a..b, (g x - deriv (deriv g) x) * v x :=
    fun a b _ g v hg hv hva hvb hdva hdvb => ibp_interval a b g v hg hv hva hvb hdva hdvb
  have h2 : ∀ (a b : ℝ), a ≤ b → ∀ (F : (ℝ → ℝ) → ℝ) (u g v : ℝ → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 g → ContDiff ℝ 2 v →
      v a = 0 → v b = 0 → deriv v a = 0 → deriv v b = 0 →
      (∀ w : ℝ → ℝ, Continuous w →
        HasDerivAt (fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * w x))
          (∫ x in a..b, g x * w x) 0) →
      HasDerivAt (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x))
        (∫ x in a..b, (g x - deriv (deriv g) x) * v x) 0 := by
    intro a b hab F u g v hu hg hv hva hvb hdva hdvb hF
    rcases contDiff_two_facts hv with ⟨_, _, hvc0, _, hvc2⟩
    have hw : Continuous (fun x => v x - deriv (deriv v) x) := hvc0.sub hvc2
    have hder := hF (fun x => v x - deriv (deriv v) x) hw
    rw [h1 a b hab g v hg hv hva hvb hdva hdvb] at hder
    have heq : (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x)) =
        fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * (v x - deriv (deriv v) x)) := by
      funext t
      congr 1
      exact second_deriv_pert u v hu hv t
    rwa [heq]
  have h3 : ∀ (g v : ℝ → ℝ),
      ContDiff ℝ 2 g → ContDiff ℝ 2 v → HasCompactSupport v →
      (∫ x : ℝ, g x * (v x - deriv (deriv v) x)) =
        ∫ x : ℝ, (g x - deriv (deriv g) x) * v x := by
    intro g v hg hv hv_supp
    obtain ⟨a, b, hab, hva, hvb, hdva, hdvb, hout, _⟩ :=
      compact_support_second_deriv_vanish hv_supp
    have hL : ∫ x : ℝ, g x * (v x - deriv (deriv v) x) =
        ∫ x in a..b, g x * (v x - deriv (deriv v) x) := by
      rw [intervalIntegral.integral_of_le hab,
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rcases hout x hx with ⟨hvx, hdvx⟩
      simp [hvx, hdvx]
    have hR : ∫ x : ℝ, (g x - deriv (deriv g) x) * v x =
        ∫ x in a..b, (g x - deriv (deriv g) x) * v x := by
      rw [intervalIntegral.integral_of_le hab,
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rcases hout x hx with ⟨hvx, _⟩
      simp [hvx]
    rw [hL, hR]
    exact h1 a b hab g v hg hv hva hvb hdva hdvb
  have h4 : ∀ (F : (ℝ → ℝ) → ℝ) (u g v : ℝ → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 g → ContDiff ℝ 2 v → HasCompactSupport v →
      (∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w →
        HasDerivAt (fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * w x))
          (∫ x : ℝ, g x * w x) 0) →
      HasDerivAt (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x))
        (∫ x : ℝ, (g x - deriv (deriv g) x) * v x) 0 := by
    intro F u g v hu hg hv hv_supp hF
    obtain ⟨_, _, _, _, _, _, _, _, hw_supp⟩ := compact_support_second_deriv_vanish hv_supp
    rcases contDiff_two_facts hv with ⟨_, _, hvc0, _, hvc2⟩
    have hw : Continuous (fun x => v x - deriv (deriv v) x) := hvc0.sub hvc2
    have hder := hF (fun x => v x - deriv (deriv v) x) hw hw_supp
    rw [h3 g v hg hv hv_supp] at hder
    have heq : (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x)) =
        fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * (v x - deriv (deriv v) x)) := by
      funext t
      congr 1
      exact second_deriv_pert u v hu hv t
    rwa [heq]
  exact ⟨h1, h2, h3, h4⟩
