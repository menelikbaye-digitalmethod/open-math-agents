import OMAStatements.S_mo_268473

namespace OMA.S_mo_268473

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace NNReal

private theorem one_lt_outer : (1 : ℝ) < Real.sqrt 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  nlinarith

private theorem annulus_closed : IsClosed annulus :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

private theorem annulus_compact : IsCompact annulus := by
  refine (isCompact_closedBall (0 : Plane) (Real.sqrt 2)).of_isClosed_subset annulus_closed ?_
  intro x hx
  simpa [mem_closedBall, dist_zero_right] using hx.2

-- A smooth cutoff preserves the original function on a neighborhood of the annulus.
private theorem annulus_open_neighborhood_extension {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hsub : annulus ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : Plane → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ x ∈ annulus, F =ᶠ[𝓝 x] f := by
  let V := U ∩ ball (0 : Plane) 3
  have hV : IsOpen V := hU.inter isOpen_ball
  have hCV : annulus ⊆ V := by
    intro x hx
    have hr : Real.sqrt 2 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact ⟨hsub hx, by simpa [mem_ball, dist_zero_right] using hx.2.trans_lt hr⟩
  obtain ⟨g, hgs, hgd, hgr⟩ := hV.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hgpos : ∀ x ∈ V, 0 < g x := by
    intro x hx
    have hn : g x ≠ 0 := by
      have h : x ∈ Function.support g := hgs ▸ hx
      exact h
    exact lt_of_le_of_ne (hgr (mem_range_self x)).1 hn.symm
  have e : ∃ x : Plane, ‖x‖ = 1 := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp
  obtain ⟨x, hx⟩ := e
  have hne : annulus.Nonempty := ⟨x, le_of_eq hx.symm, hx ▸ one_lt_outer.le⟩
  obtain ⟨z, hz, hzmin⟩ := annulus_compact.exists_isMinOn hne hgd.continuous.continuousOn
  let m := g z
  have hm : 0 < m := hgpos z (hCV hz)
  let χ : Plane → ℝ := fun x ↦ Real.smoothTransition ((g x - m / 3) / (m / 3))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hgd.sub contDiff_const).div_const _)
  let F : Plane → ℝ := fun x ↦ χ x * f x
  have hregion : IsClosed {x | m / 3 ≤ g x} := isClosed_le continuous_const hgd.continuous
  have hχs : Function.support F ⊆ {x | m / 3 ≤ g x} := by
    intro x hx
    by_contra! h
    change ¬ m / 3 ≤ g x at h
    have hc : χ x = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith : g x - m / 3 ≤ 0) (by positivity))
    exact (show F x ≠ 0 from hx) (by simp [F, hc])
  have hts : tsupport F ⊆ {x | m / 3 ≤ g x} := closure_minimal hχs hregion
  have hregionV : {x | m / 3 ≤ g x} ⊆ V := by
    intro x hx
    have : x ∈ Function.support g := show g x ≠ 0 from
      ne_of_gt ((by positivity : 0 < m / 3).trans_le hx)
    exact hgs ▸ this
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ U
    · exact hχ.contDiffAt.mul ((hf x h).contDiffAt (hU.mem_nhds h))
    · have hx : x ∉ tsupport F := fun hx ↦ h ((hregionV (hts hx)).1)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  · refine (isCompact_closedBall (0 : Plane) 3).of_isClosed_subset isClosed_closure ?_
    exact hts.trans (hregionV.trans (fun _ hx ↦ ball_subset_closedBall hx.2))
  · intro x hx
    have hxg : m / 3 + m / 3 < g x := by
      have := hzmin hx
      change m ≤ g x at this
      linarith
    filter_upwards [(isOpen_lt continuous_const hgd.continuous).mem_nhds hxg] with y hy
    have hc : χ y = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < m / 3)).2 (by
        change m / 3 + m / 3 < g y at hy
        linarith))
    simp [F, hc]

private theorem gradient_contDiff_one {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (gradient f) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by change ((↑((1 : ℕ∞) + 1) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)); exact_mod_cast le_top)
  exact (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp h

private theorem gradient_compactSupport {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  apply hf.mono'
  intro x hx
  by_contra h
  have he : f =ᶠ[𝓝 x] (0 : Plane → ℝ) := notMem_tsupport_iff_eventuallyEq.mp h
  exact (show gradient f x ≠ 0 from hx) (by simpa only [show (0 : Plane → ℝ) = (fun _ ↦ 0) from rfl, gradient_fun_const] using he.gradient_eq)

private structure GlobalFlow (v : Plane → Plane) where
  toFun : Plane × ℝ → Plane
  cont : Continuous toFun
  at_zero : ∀ x, toFun (x, 0) = x
  deriv : ∀ x t, HasDerivAt (fun s ↦ toFun (x, s)) (v (toFun (x, t))) t

-- Boundedness gives Picard–Lindelöf solutions on arbitrarily large time intervals.
-- Uniqueness identifies them on overlaps.
private theorem exists_globalFlow {v : Plane → Plane} {K L : ℝ≥0}
    (hv : LipschitzWith K v) (hb : ∀ x, ‖v x‖ ≤ L) : Nonempty (GlobalFlow v) := by
  classical
  have localFlows (R : ℝ≥0) :
      ∃ φ : Plane × ℝ → Plane,
        (∀ x ∈ closedBall (0 : Plane) R, φ (x, 0) = x ∧
          ∀ t ∈ Icc (-(R : ℝ)) R,
            HasDerivWithinAt (fun s ↦ φ (x, s)) (v (φ (x, t))) (Icc (-(R : ℝ)) R) t) ∧
        ContinuousOn φ (closedBall 0 R ×ˢ Icc (-(R : ℝ)) R) := by
    let t₀ : Icc (-(R : ℝ)) R := ⟨0, by simp⟩
    have picard : IsPicardLindelof (fun _ ↦ v) t₀ 0 (R + L * R) R L K := by
      apply IsPicardLindelof.of_time_independent (fun x _ ↦ hb x) hv.lipschitzOnWith
      simp [t₀]
    exact picard.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  choose ψ hψ hcψ using localFlows
  let box (R : ℝ≥0) : Set (Plane × ℝ) := ball 0 R ×ˢ Ioo (-(R : ℝ)) R
  have box_open (R : ℝ≥0) : IsOpen (box R) := isOpen_ball.prod isOpen_Ioo
  have cover (p : Plane × ℝ) : ∃ R : ℝ≥0, p ∈ box R := by
    let R : ℝ≥0 := ⟨max ‖p.1‖ |p.2| + 1, by positivity⟩
    have h₁ : ‖p.1‖ ≤ max ‖p.1‖ |p.2| := le_max_left ..
    have h₂ : |p.2| ≤ max ‖p.1‖ |p.2| := le_max_right ..
    refine ⟨R, ?_⟩
    change p.1 ∈ ball 0 (max ‖p.1‖ |p.2| + 1) ∧
      p.2 ∈ Ioo (-(max ‖p.1‖ |p.2| + 1)) (max ‖p.1‖ |p.2| + 1)
    rw [mem_ball, dist_zero_right]
    exact ⟨by linarith, abs_lt.mp (by linarith)⟩
  have agree (R S : ℝ≥0) (p : Plane × ℝ) (hR : p ∈ box R) (hS : p ∈ box S) :
      ψ R p = ψ S p := by
    rcases p with ⟨x, t⟩
    obtain ⟨hxR, htR⟩ := hR
    obtain ⟨hxS, htS⟩ := hS
    have hR₀ : 0 < (R : ℝ) := (norm_nonneg x).trans_lt (by simpa using hxR)
    have hS₀ : 0 < (S : ℝ) := (norm_nonneg x).trans_lt (by simpa using hxS)
    let B : ℝ := min (R : ℝ) (S : ℝ)
    have hB : 0 < B := lt_min hR₀ hS₀
    have hBR : Ioo (-B) B ⊆ Ioo (-(R : ℝ)) R := by
      apply Ioo_subset_Ioo
      · exact neg_le_neg (min_le_left ..)
      · exact min_le_left ..
    have hBS : Ioo (-B) B ⊆ Ioo (-(S : ℝ)) S := by
      apply Ioo_subset_Ioo
      · exact neg_le_neg (min_le_right ..)
      · exact min_le_right ..
    have ht : t ∈ Ioo (-B) B := by
      change -(R : ℝ) < t ∧ t < R at htR
      change -(S : ℝ) < t ∧ t < S at htS
      rw [← abs_lt] at htR htS
      exact abs_lt.mp (lt_min htR htS)
    have hder (T : ℝ≥0) (hxT : x ∈ ball 0 T) (s : ℝ) (hs : s ∈ Ioo (-(T : ℝ)) T) :
        HasDerivAt (fun s ↦ ψ T (x, s)) (v (ψ T (x, s))) s :=
      ((hψ T x (ball_subset_closedBall hxT)).2 s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    have h0 : ψ R (x, 0) = ψ S (x, 0) :=
      ((hψ R x (ball_subset_closedBall hxR)).1).trans
        ((hψ S x (ball_subset_closedBall hxS)).1).symm
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ v) (s := fun _ ↦ univ)
      (fun _ _ ↦ hv.lipschitzOnWith) (show (0 : ℝ) ∈ Ioo (-B) B from ⟨by linarith, hB⟩)
      (fun s hs ↦ ⟨hder R hxR s (hBR hs), trivial⟩)
      (fun s hs ↦ ⟨hder S hxS s (hBS hs), trivial⟩) h0 ht
  let φ : Plane × ℝ → Plane := fun p ↦ ψ (cover p).choose p
  have agreeφ (R : ℝ≥0) : EqOn φ (ψ R) (box R) :=
    fun p hp ↦ agree (cover p).choose R p (cover p).choose_spec hp
  have on_nhds (R : ℝ≥0) (p : Plane × ℝ) (hp : p ∈ box R) : φ =ᶠ[𝓝 p] ψ R :=
    Filter.eventuallyEq_of_mem ((box_open R).mem_nhds hp) (agreeφ R)
  refine ⟨⟨φ, continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩⟩
  · intro p
    obtain ⟨R, hR⟩ := cover p
    have hsub : box R ⊆ closedBall 0 R ×ˢ Icc (-(R : ℝ)) R :=
      prod_mono ball_subset_closedBall Ioo_subset_Icc_self
    exact ((hcψ R).continuousAt (mem_of_superset ((box_open R).mem_nhds hR) hsub)).congr
      (on_nhds R p hR).symm
  · intro x
    obtain ⟨R, hR⟩ := cover (x, 0)
    rw [agreeφ R hR]
    exact (hψ R x (ball_subset_closedBall hR.1)).1
  · intro x t
    obtain ⟨R, hR⟩ := cover (x, t)
    have heq : (fun s ↦ φ (x, s)) =ᶠ[𝓝 t] fun s ↦ ψ R (x, s) :=
      (on_nhds R (x, t) hR).comp_tendsto
        ((continuous_const.prodMk continuous_id).continuousAt :
          ContinuousAt (fun s : ℝ ↦ (x, s)) t)
    rw [heq.eq_of_nhds]
    exact (((hψ R x (ball_subset_closedBall hR.1)).2 t (Ioo_subset_Icc_self hR.2)).hasDerivAt
      (Icc_mem_nhds hR.2.1 hR.2.2)).congr_of_eventuallyEq heq

private theorem GlobalFlow.add {v : Plane → Plane} {K : ℝ≥0}
    (φ : GlobalFlow v) (hv : LipschitzWith K v) (x : Plane) (s t : ℝ) :
    φ.toFun (φ.toFun (x, s), t) = φ.toFun (x, t + s) := by
  have eq := ODE_solution_unique_univ (v := fun _ ↦ v) (s := fun _ ↦ univ)
    (fun _ ↦ hv.lipschitzOnWith)
    (f := fun t ↦ φ.toFun (φ.toFun (x, s), t)) (g := fun t ↦ φ.toFun (x, t + s))
    (fun t ↦ ⟨φ.deriv _ t, trivial⟩)
    (fun t ↦ ⟨by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (φ.deriv x (t + s)).scomp t ((hasDerivAt_id t).add_const s), trivial⟩)
    (t₀ := 0) (by simp [φ.at_zero])
  exact congrFun eq t

private theorem GlobalFlow.regular {v : Plane → Plane} {K : ℝ≥0}
    (φ : GlobalFlow v) (hv : LipschitzWith K v) {x : Plane} (hx : v x ≠ 0) (t : ℝ) :
    v (φ.toFun (x, t)) ≠ 0 := by
  intro h
  have eq := ODE_solution_unique_univ (v := fun _ ↦ v) (s := fun _ ↦ univ)
    (fun _ ↦ hv.lipschitzOnWith)
    (f := fun s ↦ φ.toFun (x, s)) (g := fun _ ↦ φ.toFun (x, t))
    (fun s ↦ ⟨φ.deriv x s, trivial⟩)
    (fun s ↦ ⟨by simpa [h] using hasDerivAt_const s (φ.toFun (x, t)), trivial⟩)
    (t₀ := t) rfl
  exact hx (by simpa [φ.at_zero] using congrArg v (congrFun eq 0) |>.trans h)

-- Radial clamping maps the plane minus finitely many points onto the regular annulus.
private theorem regular_annulus_preconnected {v : Plane → Plane} (hv : Continuous v)
    (hi : ∀ x ∈ annulus, v x = 0 → 1 < ‖x‖ ∧ ‖x‖ < Real.sqrt 2)
    (hd : IsDiscrete {x | x ∈ annulus ∧ v x = 0}) :
    IsPreconnected {x | x ∈ annulus ∧ v x ≠ 0} := by
  let S : Set Plane := {x | x ∈ annulus ∧ v x = 0}
  have hS : IsCompact S := annulus_compact.inter_right (isClosed_eq hv continuous_const)
  have hfinite : S.Finite := hS.finite hd
  let D : Set Plane := ({0} ∪ S)ᶜ
  have hD : IsPathConnected D := by
    apply ((finite_singleton (0 : Plane)).union hfinite).countable.isPathConnected_compl_of_one_lt_rank
    apply Module.one_lt_rank_of_one_lt_finrank
    simp
  let r (x : Plane) : ℝ := max 1 (min (Real.sqrt 2) ‖x‖)
  let clamp (x : Plane) : Plane := (r x / ‖x‖) • x
  have hz (x : Plane) (hx : x ∈ D) : x ≠ 0 := fun h ↦ hx (Or.inl h)
  have hrc : Continuous r := continuous_const.max (continuous_const.min continuous_norm)
  have hclamp : ContinuousOn clamp D :=
    (hrc.continuousOn.div continuous_norm.continuousOn
      (fun x hx ↦ norm_ne_zero_iff.mpr (hz x hx))).smul continuousOn_id
  have norm_clamp (x : Plane) (hx : x ≠ 0) : ‖clamp x‖ = r x := by
    have hr : 0 ≤ r x := zero_le_one.trans (le_max_left ..)
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [show clamp x = (r x / ‖x‖) • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr hn.le), div_mul_cancel₀ _ hn.ne']
  have stays (x : Plane) (hx : x ≠ 0) : clamp x ∈ annulus := by
    change 1 ≤ ‖clamp x‖ ∧ ‖clamp x‖ ≤ Real.sqrt 2
    rw [norm_clamp x hx]
    exact ⟨le_max_left .., max_le one_lt_outer.le (min_le_left ..)⟩
  have fixes (x : Plane) (hx : x ∈ annulus) : clamp x = x := by
    have hn : ‖x‖ ≠ 0 := by have : 1 ≤ ‖x‖ := hx.1; linarith
    change (max 1 (min (Real.sqrt 2) ‖x‖) / ‖x‖) • x = x
    rw [min_eq_right hx.2, max_eq_right hx.1, div_self hn, one_smul]
  have interior_of_image (x : Plane) (hx : x ≠ 0)
      (h : 1 < ‖clamp x‖ ∧ ‖clamp x‖ < Real.sqrt 2) : x ∈ annulus := by
    rw [norm_clamp x hx] at h
    change 1 < max 1 (min (Real.sqrt 2) ‖x‖) ∧
      max 1 (min (Real.sqrt 2) ‖x‖) < Real.sqrt 2 at h
    have hl : 1 < ‖x‖ := by
      by_contra! hl
      rw [max_eq_left ((min_le_right _ _).trans hl)] at h
      exact (lt_irrefl 1) h.1
    have hr : ‖x‖ < Real.sqrt 2 := by
      by_contra! hr
      rw [min_eq_left hr, max_eq_right one_lt_outer.le] at h
      exact (lt_irrefl _) h.2
    exact ⟨hl.le, hr.le⟩
  have himage : clamp '' D = {x | x ∈ annulus ∧ v x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hn := hz y hy
      have hay := stays y hn
      refine ⟨hay, ?_⟩
      intro hc
      have hy' := interior_of_image y hn (hi _ hay hc)
      have : y ∈ S := ⟨hy', by rwa [fixes y hy'] at hc⟩
      exact hy (Or.inr this)
    · rintro ⟨hx, hreg⟩
      refine ⟨x, ?_, fixes x hx⟩
      intro h
      rcases h with h0 | hc
      · have he : x = 0 := h0
        have hr : 1 ≤ ‖x‖ := hx.1
        rw [he, norm_zero] at hr
        norm_num at hr
      · exact hreg hc.2
  rw [← himage]
  exact (hD.image' hclamp).isConnected.isPreconnected

-- Use the first upper-level hit and the last preceding lower-level hit.
private theorem between_levels {r : ℝ → ℝ} (hr : Continuous r) {u v A B : ℝ}
    (huv : u ≤ v) (hA : r u ≤ A) (hAB : A < B) (hB : B ≤ r v) :
    ∃ a b, a < b ∧ r a = A ∧ r b = B ∧ ∀ t ∈ Icc a b, A ≤ r t ∧ r t ≤ B := by
  let upper := Icc u v ∩ r ⁻¹' {B}
  have hupper : IsCompact upper :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hr)
  obtain ⟨b, hb⟩ := hupper.exists_isLeast
    (by
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc huv hr.continuousOn
        (show B ∈ Icc (r u) (r v) from ⟨hA.trans hAB.le, hB⟩)
      exact ⟨t, ht, hrt⟩)
  have hb' : b ∈ Icc u v := hb.1.1
  have rb : r b = B := hb.1.2
  let lower := Icc u b ∩ r ⁻¹' {A}
  have hlower : IsCompact lower :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hr)
  obtain ⟨a, ha⟩ := hlower.exists_isGreatest
    (by
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hb'.1 hr.continuousOn
        (show A ∈ Icc (r u) (r b) from ⟨hA, rb ▸ hAB.le⟩)
      exact ⟨t, ht, hrt⟩)
  have ha' : a ∈ Icc u b := ha.1.1
  have ra : r a = A := ha.1.2
  have hab : a < b := lt_of_le_of_ne ha'.2 (fun h ↦ hAB.ne (ra.symm.trans (h ▸ rb)))
  refine ⟨a, b, hab, ra, rb, ?_⟩
  intro t ht
  constructor
  · by_contra! h
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht.2 hr.continuousOn
      (show A ∈ Icc (r t) (r b) from ⟨h.le, rb ▸ hAB.le⟩)
    have hts : t < s := lt_of_le_of_ne hs.1 (fun e ↦ h.ne (e ▸ hsr))
    exact (ht.1.trans_lt hts).not_ge (ha.2 ⟨⟨ha'.1.trans (ht.1.trans hs.1), hs.2⟩, hsr⟩)
  · by_contra! h
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht.1 hr.continuousOn
      (show B ∈ Icc (r a) (r t) from ⟨ra ▸ hAB.le, h.le⟩)
    have hst : s < t := lt_of_le_of_ne hs.2 (fun e ↦ h.ne' (e ▸ hsr))
    exact (hst.trans_le ht.2).not_ge (hb.2 ⟨⟨ha'.1.trans hs.1, (hs.2.trans ht.2).trans hb'.2⟩, hsr⟩)

private theorem trajectory_of_radial_range {f : Plane → ℝ} (φ : GlobalFlow (gradient f))
    (x : Plane) {s t : ℝ} (hs : ‖φ.toFun (x, s)‖ ≤ 1)
    (ht : Real.sqrt 2 ≤ ‖φ.toFun (x, t)‖) : JoinsBoundaries f := by
  let r (t : ℝ) := ‖φ.toFun (x, t)‖
  have hr : Continuous r := (φ.cont.comp (continuous_const.prodMk continuous_id)).norm
  rcases le_total s t with hst | hts
  · obtain ⟨a, b, hab, ha, hb, hmap⟩ := between_levels hr hst hs one_lt_outer ht
    exact ⟨a, b, fun s ↦ φ.toFun (x, s), hab, hmap, Or.inl ⟨ha, hb⟩,
      fun s _ ↦ (φ.deriv x s).hasDerivWithinAt⟩
  · obtain ⟨a, b, hab, ha, hb, hmap⟩ := between_levels hr.neg hts (neg_le_neg ht)
      (neg_lt_neg one_lt_outer) (neg_le_neg hs)
    refine ⟨a, b, fun s ↦ φ.toFun (x, s), hab, ?_, Or.inr ⟨neg_injective ha, neg_injective hb⟩,
      fun s _ ↦ (φ.deriv x s).hasDerivWithinAt⟩
    intro s hs
    have h := hmap s hs
    exact ⟨neg_le_neg_iff.mp h.2, neg_le_neg_iff.mp h.1⟩

private theorem increases_along_flow {f : Plane → ℝ} (hf : Differentiable ℝ f)
    {K : ℝ≥0} (hK : LipschitzWith K (gradient f)) (φ : GlobalFlow (gradient f))
    {x : Plane} (hx : gradient f x ≠ 0) :
    StrictMono (fun t ↦ f (φ.toFun (x, t))) := by
  apply strictMono_of_deriv_pos
  intro t
  let p := φ.toFun (x, t)
  have hgrad := (hf p).hasGradientAt
  have hd := hgrad.hasFDerivAt.comp_hasDerivAt t (φ.deriv x t)
  change 0 < deriv (f ∘ fun t ↦ φ.toFun (x, t)) t
  rw [hd.deriv]
  change 0 < (InnerProductSpace.toDual ℝ Plane (gradient f p)) (gradient f p)
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_self_pos] using φ.regular hK hx t

-- The closure of a trapped forward orbit would have a maximizer of the function.
-- A regular point cannot maximize it there, and a local minimum cannot either.
private theorem exits_annulus {f : Plane → ℝ} (hf : Differentiable ℝ f)
    {K : ℝ≥0} (hK : LipschitzWith K (gradient f)) (φ : GlobalFlow (gradient f))
    (hmin : ∀ x ∈ annulus, gradient f x = 0 → IsLocalMin f x)
    {x : Plane} (hx : gradient f x ≠ 0) :
    ∃ t ≥ (0 : ℝ), φ.toFun (x, t) ∉ annulus := by
  by_contra! h
  let P := (fun t ↦ φ.toFun (x, t)) '' Ici (0 : ℝ)
  have hP : P ⊆ annulus := by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  have hclosure : closure P ⊆ annulus := closure_minimal hP annulus_closed
  have hcomp : IsCompact (closure P) :=
    annulus_compact.of_isClosed_subset isClosed_closure hclosure
  have hne : (closure P).Nonempty := ⟨φ.toFun (x, 0), subset_closure (show φ.toFun (x, 0) ∈ P from
    ⟨0, self_mem_Ici, rfl⟩)⟩
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne hf.continuous.continuousOn
  have hstable (t : ℝ) (ht : 0 ≤ t) :
      MapsTo (fun y ↦ φ.toFun (y, t)) (closure P) (closure P) := by
    have hmaps : MapsTo (fun y ↦ φ.toFun (y, t)) P P := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨t + s, add_nonneg ht hs, (φ.add hK x s t).symm⟩
    exact hmaps.closure (φ.cont.comp (continuous_id.prodMk continuous_const))
  have hpcrit : gradient f p = 0 := by
    by_contra hpreg
    have hinc := increases_along_flow hf hK φ hpreg (show (0 : ℝ) < 1 by norm_num)
    change f (φ.toFun (p, 0)) < f (φ.toFun (p, 1)) at hinc
    rw [φ.at_zero] at hinc
    exact hinc.not_ge (hmax (hstable 1 (by norm_num) hp))
  have hpmin : {q | f p ≤ f q} ∈ 𝓝 p := hmin p (hclosure hp) hpcrit
  obtain ⟨q, hqmin, hq⟩ := mem_closure_iff_nhds.mp hp _ hpmin
  obtain ⟨s, hs, rfl⟩ : q ∈ P := hq
  have hinc := increases_along_flow hf hK φ hx (show s < s + 1 by linarith)
  have hlarge := hmax (subset_closure (show φ.toFun (x, s + 1) ∈ P from
    ⟨s + 1, mem_Ici.mpr (add_nonneg (mem_Ici.mp hs) zero_le_one), rfl⟩))
  exact (lt_of_le_of_lt hqmin hinc).not_ge hlarge

-- Continuity makes the two possible exit sets open. An orbit meeting both
-- sides contains a joining segment, even if it grazes a circle before exiting.
private theorem joins_of_compactly_supported_smooth {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (hc : ∀ x ∈ annulus, gradient f x = 0 →
      1 < ‖x‖ ∧ ‖x‖ < Real.sqrt 2 ∧ IsLocalMin f x)
    (hd : IsDiscrete {x | x ∈ annulus ∧ gradient f x = 0}) :
    JoinsBoundaries f := by
  have hgs := gradient_compactSupport hfs
  have hgd := gradient_contDiff_one hf
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgs hgd one_ne_zero
  obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hgd.continuous
  let L : ℝ≥0 := ⟨max M 0, le_max_right ..⟩
  have hb (x : Plane) : ‖gradient f x‖ ≤ L := (hM x).trans (le_max_left ..)
  obtain ⟨φ⟩ := exists_globalFlow hK hb
  let D : Set Plane := {x | x ∈ annulus ∧ gradient f x ≠ 0}
  have hD : IsPreconnected D :=
    regular_annulus_preconnected hgd.continuous
      (fun x hx hz ↦ ⟨(hc x hx hz).1, (hc x hx hz).2.1⟩) hd
  let A : Set Plane := ⋃ t : ℝ, {x | ‖φ.toFun (x, t)‖ < 1}
  let B : Set Plane := ⋃ t : ℝ, {x | Real.sqrt 2 < ‖φ.toFun (x, t)‖}
  have ht (t : ℝ) : Continuous (fun x ↦ ‖φ.toFun (x, t)‖) :=
    (φ.cont.comp (continuous_id.prodMk continuous_const)).norm
  have hA : IsOpen A := isOpen_iUnion (fun t ↦ isOpen_lt (ht t) continuous_const)
  have hB : IsOpen B := isOpen_iUnion (fun t ↦ isOpen_lt continuous_const (ht t))
  have hcover : D ⊆ A ∪ B := by
    rintro x ⟨hx, hreg⟩
    obtain ⟨t, _, hout⟩ := exits_annulus (hf.differentiable (by simp)) hK φ
      (fun y hy hz ↦ (hc y hy hz).2.2) hreg
    have hout' : ¬ (1 ≤ ‖φ.toFun (x, t)‖ ∧ ‖φ.toFun (x, t)‖ ≤ Real.sqrt 2) := hout
    by_cases h : ‖φ.toFun (x, t)‖ < 1
    · exact Or.inl (mem_iUnion_of_mem t h)
    · exact Or.inr (mem_iUnion_of_mem t (lt_of_not_ge (fun hb ↦ hout' ⟨le_of_not_gt h, hb⟩)))
  by_contra hno
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x hxA hxB
    obtain ⟨s, hs⟩ := mem_iUnion.mp hxA
    obtain ⟨t, ht⟩ := mem_iUnion.mp hxB
    exact hno (trajectory_of_radial_range φ x (le_of_lt hs) (le_of_lt ht))
  let e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let y : Plane := Real.sqrt 2 • e
  have hy : ‖y‖ = Real.sqrt 2 := by
    simp [y, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg, Real.sqrt_nonneg]
  have heA : e ∈ annulus := ⟨he.ge, he ▸ one_lt_outer.le⟩
  have hyA : y ∈ annulus := ⟨hy ▸ one_lt_outer.le, hy.le⟩
  have heD : e ∈ D := ⟨heA, fun hz ↦ (hc _ heA hz).1.ne' he⟩
  have hyD : y ∈ D := ⟨hyA, fun hz ↦ (hc _ hyA hz).2.1.ne hy⟩
  rcases hD.subset_or_subset hA hB hdis hcover with h | h
  · obtain ⟨s, hs⟩ := mem_iUnion.mp (h hyD)
    exact hno (trajectory_of_radial_range φ y (le_of_lt hs) (by rw [φ.at_zero, hy]))
  · obtain ⟨t, ht⟩ := mem_iUnion.mp (h heD)
    exact hno (trajectory_of_radial_range φ e (by rw [φ.at_zero, he]) (le_of_lt ht))

end OMA.S_mo_268473

open OMA.S_mo_268473 in
theorem OMA.solution : type_of% @OMA.S_mo_268473.main := by
  intro f U hU hsub hf hc hd
  obtain ⟨F, hF, hFs, heq⟩ := annulus_open_neighborhood_extension hU hsub hf
  have hgrad (x : Plane) (hx : x ∈ annulus) : gradient F x = gradient f x :=
    (heq x hx).gradient_eq
  have hcF (x : Plane) (hx : x ∈ annulus) (hz : gradient F x = 0) :
      1 < ‖x‖ ∧ ‖x‖ < Real.sqrt 2 ∧ IsLocalMin F x := by
    obtain ⟨hl, hr, hmin⟩ := hc x hx ((hgrad x hx).symm.trans hz)
    exact ⟨hl, hr, hmin.congr (heq x hx).symm⟩
  have hdF : IsDiscrete {x | x ∈ annulus ∧ gradient F x = 0} := by
    convert hd using 1
    ext x
    constructor <;> rintro ⟨hx, hz⟩
    · exact ⟨hx, (hgrad x hx).symm.trans hz⟩
    · exact ⟨hx, (hgrad x hx).trans hz⟩
  obtain ⟨a, b, γ, hab, hmap, hend, hder⟩ :=
    joins_of_compactly_supported_smooth hF hFs hcF hdF
  refine ⟨a, b, γ, hab, hmap, hend, ?_⟩
  intro t ht
  simpa only [hgrad _ (hmap ht)] using hder t ht
