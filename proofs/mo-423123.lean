import OMAStatements.S_mo_423123
import Mathlib
open OMA.S_mo_423123 Set Complex Filter Topology
private abbrev U : Set ℂ := {z | 0 < z.im}
private def liftF (h : ℂ → ℂ) (z : ℂ) : Fiber := (h z, 0, 0)
private lemma hU : IsOpen U := isOpen_lt continuous_const continuous_im
private lemma extLift {V : Set ℂ} {g : ℂ → ℂ} (h : IsOpen V) (hu : U ⊆ V) (hz : V ⊆ star) (ha : AnalyticOnNhd ℂ g V) (he : EqOn g log U) : Ext U (liftF log) V := by
  refine ⟨h, hu, hz, liftF g, ?_, fun _ _ => rfl, fun z hz => ?_⟩
  · intro z hz
    exact (ha z hz).prod (analyticAt_const.prod analyticAt_const)
  · simp [liftF, he hz]
private lemma logA : AnalyticOnNhd ℂ log slitPlane := fun _ hz => analyticAt_id.clog hz
private lemma subA : U ⊆ slitPlane := fun _ hz => mem_slitPlane_iff.mpr (.inr (ne_of_gt hz))
private lemma starA : slitPlane ⊆ star := fun _ hz => slitPlane_ne_zero hz
private lemma extA : Ext U (liftF log) slitPlane := extLift isOpen_slitPlane subA starA logA (fun _ _ => rfl)
private abbrev B : Set ℂ := (fun z : ℂ => -z) ⁻¹' slitPlane
private lemma extB : Ext U (liftF log) B := by
  apply extLift (g := fun z => log (-1) + log (-z)) (isOpen_slitPlane.preimage continuous_neg)
  · intro z hz
    apply mem_slitPlane_iff.mpr
    right
    simpa using (ne_of_gt hz : z.im ≠ 0)
  · intro z hz h0
    have := slitPlane_ne_zero hz
    exact this (by simp [show z = 0 from h0])
  · intro z hz
    exact analyticAt_const.add (analyticAt_id.neg.clog hz)
  · intro z hz
    have hn : z ≠ 0 := slitPlane_ne_zero (subA hz)
    have harg : (-z).arg < 0 := arg_neg_iff.mpr (by simpa using (show 0 < z.im from hz))
    have h := log_mul (x := -1) (y := -z) (by norm_num) (neg_ne_zero.mpr hn) (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg (-z), Real.pi_pos])
    simpa using h.symm
private lemma noCof {V : Set ℂ} (hv : Ext U (liftF log) V) (hfin : (star \ V).Finite) : False := by
  obtain ⟨_, huv, _, g, hg, _, he⟩ := hv
  obtain ⟨M, hM⟩ := (hfin.image (fun z : ℂ => Real.log ‖z‖)).bddAbove
  let D : Set ℂ := {w | M < w.re}
  have hD : ∀ w ∈ D, exp w ∈ V := by
    intro w hw
    by_contra hh
    have h := hM (mem_image_of_mem (fun z : ℂ => Real.log ‖z‖) (show exp w ∈ star \ V from ⟨exp_ne_zero _, hh⟩))
    simp [norm_exp] at h
    exact (not_lt_of_ge h) hw
  let p : ℂ := ((M + 1 : ℝ) : ℂ) + (Real.pi / 2 : ℝ) * I
  have hp : p ∈ D := by simp [D,p]
  have hpi : p.im = Real.pi / 2 := by simp [p]
  have hop : IsOpen {w : ℂ | 0 < w.im ∧ w.im < Real.pi} := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have eq : (fun w => (g (exp w)).1) =ᶠ[𝓝 p] id := by
    filter_upwards [hop.mem_nhds (by change 0 < p.im ∧ p.im < Real.pi; rw [hpi]; constructor <;> linarith [Real.pi_pos])] with w hw
    have hu : exp w ∈ U := by change 0 < (exp w).im; rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
    simpa [liftF, log_exp (by linarith [hw.1, Real.pi_pos] : -Real.pi < w.im) hw.2.le] using congrArg Prod.fst (he hu)
  have ha : AnalyticOnNhd ℂ (fun w => (g (exp w)).1) D := fun w hw => analyticAt_fst.comp ((hg _ (hD w hw)).comp analyticAt_cexp)
  have hd : IsPreconnected D := (convex_halfSpace_re_gt M).isPreconnected
  have H := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hd hp eq
  have hq : p + 2 * (Real.pi : ℂ) * I ∈ D := by simpa [D] using hp
  have Hq := H hq
  have Hp := H hp
  simp [exp_add] at Hq Hp
  have := congrArg Complex.im (Hp.symm.trans Hq)
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_423123.main := by
  refine ⟨U, liftF log, ⟨I, by change 0 < I.im; simp⟩, ?_, extLift hU Subset.rfl (subA.trans starA) (logA.mono subA) (fun _ _ => rfl), ?_, ?_⟩
  · exact ⟨⟨I, by change 0 < I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  · rintro ⟨V,hV,h⟩
    apply noCof hV
    apply Set.Finite.subset (s := (∅ : Set ℂ)) finite_empty
    intro z hz
    obtain ⟨hn, hnV⟩ := hz
    exfalso
    apply hnV
    by_cases ha : z ∈ slitPlane
    · exact h _ extA ha
    · apply h _ extB
      rw [mem_slitPlane_iff] at ha
      push Not at ha
      apply mem_slitPlane_iff.mpr
      left
      simp only [neg_re]
      have hn' : z ≠ 0 := hn
      have hr : z.re ≠ 0 := fun hh => hn' (Complex.ext (by simpa using hh) (by simpa using ha.2))
      linarith [lt_of_le_of_ne ha.1 hr]
  · rintro ⟨V,hV,hfin⟩
    exact noCof hV hfin
