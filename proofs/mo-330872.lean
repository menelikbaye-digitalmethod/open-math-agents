import OMAStatements.S_mo_330872
import Mathlib
open OMA.S_mo_330872 Filter Topology
private def a (p : Pt) := p.1-p.2*(p.1^2+p.2^2)
private def b (p : Pt) := p.2+p.1*(p.1^2+p.2^2)
private theorem obstruction : ¬ Assertion := by
 intro h
 obtain ⟨U,ho,hu,F,H,hs,hg⟩ := h a b (fun p => -4*p.2) (fun p => 4*p.1) (by unfold a; fun_prop) (by unfold b; fun_prop) (by fun_prop) (by fun_prop) (by
   intro x y
   unfold a b
   rw [show deriv (fun t : ℝ => y+t*(t^2+y^2)) x = 0+(1*(x^2+y^2)+x*(2*x^1*1+0)) by
         apply HasDerivAt.deriv; convert (hasDerivAt_const x y).add ((hasDerivAt_id x).mul (((hasDerivAt_id x).pow 2).add_const (y^2))) using 1 <;> first | rfl | (simp <;> ring),
       show deriv (fun t : ℝ => x-t*(x^2+t^2)) y = 0-(1*(x^2+y^2)+y*(0+2*y^1*1)) by
         apply HasDerivAt.deriv; convert (hasDerivAt_const y x).sub ((hasDerivAt_id y).mul (((hasDerivAt_id y).pow 2).const_add (x^2))) using 1 <;> first | rfl | (simp <;> ring)]
   ring)
 have hn : ∃ i, H i 0 ≠ 0 := by
   by_contra! hh
   exact (hg 0 hu).1 (by simp [hh])
 obtain ⟨i,hi⟩ := hn
 have hn' := ((hs i).2.continuousOn.continuousAt (ho.mem_nhds hu)).eventually_ne hi
 obtain ⟨s,hs0,hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (ho.mem_nhds hu) hn')
 let r := s/2
 have hr : 0 < r := by dsimp [r]; positivity
 let γ : ℝ → Pt := fun t => (r*Real.cos t,r*Real.sin t)
 have hm (t) : γ t ∈ U ∧ H i (γ t) ≠ 0 := by
   apply hball
   simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, γ, abs_mul, abs_of_pos hr]
   constructor <;> nlinarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t, show r=s/2 from rfl]
 let f := F i ∘ γ
 have hd (t) : HasDerivAt f (H i (γ t)*r^4) t := by
   have hc := ((hs i).1.contDiffAt (ho.mem_nhds (hm t).1)).differentiableAt (by simp)
   have ht := hc.hasFDerivAt.comp_hasDerivAt t (((Real.hasDerivAt_cos t).const_mul r).prodMk ((Real.hasDerivAt_sin t).const_mul r))
   apply ht.congr_deriv
   rw [(hg _ (hm t).1).2 i]
   dsimp [γ,a,b]
   linear_combination H i (r * Real.cos t, r * Real.sin t) * r^4 * (Real.sin t ^ 2 + Real.cos t ^ 2 + 1) * (Real.sin_sq_add_cos_sq t)
 obtain ⟨t,_,hz⟩ := exists_hasDerivAt_eq_zero (f := f) (show 0 < 2*Real.pi by positivity) (fun t _ => (hd t).continuousAt.continuousWithinAt) (by simp [f,γ]) (fun t _ => hd t)
 exact (mul_ne_zero (hm t).2 (pow_ne_zero _ hr.ne')) hz

theorem OMA.solution : type_of% @OMA.S_mo_330872.main := by
 refine ⟨obstruction, ?_⟩
 intro m n _ _ U p ho hp α W s hs ⟨i,hi⟩ hd
 obtain ⟨O,hsub,hO,hpO⟩ := mem_nhds_iff.mp (Filter.inter_mem (ho.mem_nhds hp) (((hs i).2.continuousOn.continuousAt (ho.mem_nhds hp)).eventually_ne hi))
 have sub : O ⊆ U := fun x hx => (hsub hx).1
 exact ⟨O,sub,hO,hpO,s i,W i,(hs i).2.mono sub,(hs i).1.mono sub,fun x hx => ⟨(hsub hx).2,hd x (sub hx) i⟩⟩
