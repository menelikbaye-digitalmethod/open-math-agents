import OMAStatements.S_mo_206271
import Mathlib
open OMA.S_mo_206271 Filter Topology
private noncomputable def f (p : P) := Real.cos p.1 + Real.cos p.2
private lemma fx (p : P) : dx f p = -Real.sin p.1 := by
  simpa [dx, f] using (Real.hasDerivAt_cos p.1).add_const (Real.cos p.2) |>.deriv
private lemma fy (p : P) : dy f p = -Real.sin p.2 := by
  simpa [dy, f] using (Real.hasDerivAt_cos p.2).const_add (Real.cos p.1) |>.deriv
private lemma hxx (p : P) : dx (dx f) p = -Real.cos p.1 := by
  change deriv (fun s : ℝ => dx f (s,p.2)) p.1 = _
  rw [show (fun s : ℝ => dx f (s,p.2)) = (fun s => -Real.sin s) by
    funext s; exact fx (s,p.2)]
  exact (Real.hasDerivAt_sin p.1).neg.deriv
private lemma hyy (p : P) : dy (dy f) p = -Real.cos p.2 := by
  change deriv (fun s : ℝ => dy f (p.1,s)) p.2 = _
  rw [show (fun s : ℝ => dy f (p.1,s)) = (fun s => -Real.sin s) by
    funext s; exact fy (p.1,s)]
  exact (Real.hasDerivAt_sin p.2).neg.deriv
private lemma axis (g : ℝ → ℝ) (hg : ContinuousAt g 0) (h : ∀ᶠ t in 𝓝 (0:ℝ), Real.sin t * g t = 0) : g 0 = 0 := by
  by_contra hn
  have he := hg.eventually_ne hn
  have hz : ∀ᶠ t in 𝓝 (0:ℝ), Real.sin t = 0 := by
    filter_upwards [h,he] with t ht ht' using (mul_eq_zero.mp ht).resolve_right ht'
  have eq : Real.sin =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := hz
  have hd := eq.deriv_eq
  simpa using hd

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206271.main) := by
 intro H
 obtain ⟨U,v,hU,h0,hv,hn,hl⟩ := H f (-1) (by unfold f; fun_prop) ⟨0,by norm_num [f]⟩ (by simp [f]) (by simp [f]) (by
  intro p
  rw [hxx p, hyy p]
  simp only [f]
  ring)
 have hc : ContinuousAt v (0,0) := hv.continuousOn.continuousAt (hU.mem_nhds h0)
 have hx : ContinuousAt (fun t : ℝ => (t,(0:ℝ))) 0 := by fun_prop
 have hy : ContinuousAt (fun t : ℝ => ((0:ℝ),t)) 0 := by fun_prop
 have ax : (v (0,0)).2 = 0 := by
  apply axis (fun t => (v (t,0)).2) (continuous_snd.continuousAt.comp (hc.comp (f := fun t : ℝ => (t,(0:ℝ))) hx))
  have hu : U ∈ 𝓝 (0:P) := hU.mem_nhds h0
  have he : ∀ᶠ t : ℝ in 𝓝 0, (t,0) ∈ U := hx.preimage_mem_nhds hu
  filter_upwards [he] with t ht
  simpa [fx,fy] using hl (t,0) ht
 have ay : (v (0,0)).1 = 0 := by
  apply axis (fun t => (v (0,t)).1) (continuous_fst.continuousAt.comp (hc.comp (f := fun t : ℝ => ((0:ℝ),t)) hy))
  have hu : U ∈ 𝓝 (0:P) := hU.mem_nhds h0
  have he : ∀ᶠ t : ℝ in 𝓝 0, (0,t) ∈ U := hy.preimage_mem_nhds hu
  filter_upwards [he] with t ht
  simpa [fx,fy] using (hl (0,t) ht).symm
 exact hn (0,0) h0 (Prod.ext ay ax)
