import OMAStatements.S_mo_344197
import Mathlib
open OMA.S_mo_344197 Set
open scoped Topology
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344197.main) := by
  intro h
  obtain ⟨f,hc,hd,he,hb⟩ := h (fun _ => 0) (fun _ => -e 0) contDiff_const contDiff_const (by simp [D])
  let v := e 0
  have hv : ‖v‖ = 1 := by simp [v,e]
  let g : ℝ → ℝ := fun t => inner ℝ (f (t • v)) v
  have hin (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : t • v ∈ Metric.ball (0:E) 1 := by simpa [Metric.mem_ball,dist_zero_right,norm_smul,hv,Real.norm_eq_abs,abs_lt] using ht
  have hcl (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : t • v ∈ Metric.closedBall (0:E) 1 := by simpa [Metric.mem_closedBall,dist_zero_right,norm_smul,hv,Real.norm_eq_abs,abs_le] using ht
  have cg : ContinuousOn g (Icc (-1) 1) := (hc.comp (by fun_prop : ContinuousOn (fun t : ℝ => t • v) _) hcl).inner continuousOn_const
  have dg (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : HasDerivAt g 1 t := by
    have hf := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (hin t ht))).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => s • v) v t := by simpa using (hasDerivAt_id t).smul_const v
    have hh := (hf.comp_hasDerivAt t hl).inner ℝ (hasDerivAt_const t v)
    have hx : fderiv ℝ f (t • v) v = v := neg_injective (he _ (hin t ht)).2
    simp [Function.comp_def,hx,real_inner_self_eq_norm_sq,hv] at hh
    exact hh
  obtain ⟨c,hm,hc'⟩ := exists_deriv_eq_slope g (by norm_num : (-1:ℝ) < 1) cg (fun t ht => (dg t ht).differentiableAt.differentiableWithinAt)
  have hp := hb v (by simpa [Metric.mem_sphere] using hv)
  have hn := hb (-v) (by simpa [Metric.mem_sphere] using hv)
  simp at hn
  rw [(dg c hm).deriv] at hc'
  norm_num [g,hp,hn] at hc'
