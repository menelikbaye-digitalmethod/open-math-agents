import OMAStatements.S_mo_275907
import Mathlib
open Set Filter Topology OMA.S_mo_275907
private lemma line_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) {t : ℝ} (ht : t ∈ Icc 0 1) : x + t • (y-x) ∈ segment ℝ x y := by
  refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
  module
private lemma line_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) : Continuous (fun t : ℝ => x + t • (y-x)) := by fun_prop
theorem OMA.solution : type_of% @OMA.S_mo_275907.main := by
  intro E _ _ _ U a hU ha hs A hA
  constructor
  · rintro ⟨S,hS⟩
    have ft (x y : E) (hxy : segment ℝ x y ⊆ U) : work A x y = S y - S x := by
      let l := fun t : ℝ => x + t • (y-x)
      have hm : MapsTo l (uIcc 0 1) U := fun t ht => hxy (line_mem x y (by simpa using ht))
      have hd (t : ℝ) (ht : t ∈ uIcc 0 1) : HasDerivAt (fun s => S (l s)) (A (l t) (y-x)) t := by
        apply (hS _ (hm ht)).comp_hasDerivAt
        simpa [l] using (((hasDerivAt_id t).smul_const (y-x)).const_add x)
      have hc := (hA.comp (line_cont x y).continuousOn hm).clm_apply (continuousOn_const (c := y-x))
      simpa [work,l] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    intro x hx y hy hxy
    rw [ft _ _ (hs.segment_subset hx), ft _ _ hxy, ft _ _ (hs.segment_subset hy)]
    ring
  · intro h
    refine ⟨work A a, fun x hx => ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have hc := Metric.continuousAt_iff.mp (hA.continuousAt (hU.mem_nhds hx)) ε hε
    obtain ⟨r,hr,hr'⟩ := hc
    obtain ⟨s,hs',hsU⟩ := Metric.isOpen_iff.mp hU x hx
    filter_upwards [Metric.ball_mem_nhds (0:E) (lt_min hr hs')] with d hd
    have hd' : ‖d‖ < min r s := by simpa [Metric.mem_ball] using hd
    have hb : x+d ∈ Metric.ball x (min r s) := by simpa [Metric.mem_ball,dist_eq_norm] using hd'
    have hseg := (convex_ball x (min r s)).segment_subset (Metric.mem_ball_self (lt_min hr hs')) hb
    have hsub := (Metric.ball_subset_ball (min_le_right r s)).trans hsU
    have he := h x hx (x+d) (hsub hb) (hseg.trans hsub)
    have hi : work A a (x+d) - work A a x = work A x (x+d) := by linarith
    change ‖work A a (x+d) - work A a x - A x d‖ ≤ ε * ‖d‖
    rw [hi]
    simp only [work, add_sub_cancel_left]
    have ht (t : ℝ) (ht : t ∈ uIcc 0 1) : x+t • d ∈ Metric.ball x (min r s) := by simpa using hseg (line_mem x (x+d) (by simpa using ht))
    have hc' : ContinuousOn (fun t : ℝ => A (x+t • d) d) (uIcc 0 1) := by
      apply ContinuousOn.clm_apply _ continuousOn_const
      apply hA.comp (by fun_prop)
      exact fun t tmem => hsub (ht t tmem)
    rw [← show (∫ _t in (0:ℝ)..1, A x d) = A x d by simp, ← intervalIntegral.integral_sub hc'.intervalIntegrable intervalIntegrable_const]
    have bound (t : ℝ) (ht' : t ∈ uIoc 0 1) : ‖A (x+t • d) d - A x d‖ ≤ ε * ‖d‖ := by
      calc
        _ ≤ ‖A (x+t • d) - A x‖ * ‖d‖ := (A (x+t • d) - A x).le_opNorm d
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt (by simpa [dist_eq_norm] using hr' (lt_of_lt_of_le (ht t ⟨ht'.1.le, ht'.2⟩) (min_le_left r s)))) (norm_nonneg d)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => A (x+t • d) d - A x d) bound
