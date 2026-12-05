import OMAStatements.S_mo_116231
import Mathlib
open Set Filter Topology
open scoped Manifold ContDiff
open OMA.S_mo_116231
theorem OMA.solution : type_of% @OMA.S_mo_116231.main := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ f hf hs x v
  change F at v
  let c := chartAt F (f x)
  let p := c (f x)
  have hp : p ∈ c.target := c.map_source (mem_chart_source F (f x))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp c.open_target p hp
  let a := r / (‖v‖ + 1)
  have ha : 0 < a := div_pos hr (by positivity)
  let b : ℝ → F := fun t => p + t • (a • v)
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) : b t ∈ c.target := by
    apply hball
    simp only [Metric.mem_ball, dist_eq_norm, b, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_pos ha]
    have he : a * (‖v‖ + 1) = r := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ha.le (norm_nonneg v))]
  let H := c.symm ∘ b
  have hH : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,F) ∞ H (Icc 0 1) := by
    apply contMDiffOn_chart_symm.comp _ (fun t ht => hb t ht)
    apply ContMDiff.contMDiffOn; apply ContDiff.contMDiff; dsimp [b]; fun_prop
  obtain ⟨l,hl,hstart,hproj⟩ := hs x H hH (by simpa [H,b,p] using c.left_inv (mem_chart_source F (f x)))
  subst x
  have hmem : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hud := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) 0 hmem
  have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hud
  have hld := (hl 0 hmem).mdifferentiableWithinAt (by simp)
  have hfd := hf.mdifferentiable (by simp) (l 0)
  have hchain := mfderiv_comp_mfderivWithin 0 hfd hld hu
  have hchart : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) c (f (l 0)) := (contMDiffOn_chart (I := 𝓘(ℝ,F)) (n := ∞) _ (mem_chart_source F _)).contMDiffAt (c.open_source.mem_nhds (mem_chart_source F _)) |>.mdifferentiableAt (by simp)
  have hchain2 := mfderiv_comp_mfderivWithin 0 hchart (hfd.comp_mdifferentiableWithinAt 0 hld) hu
  simp only [Function.comp_apply] at hchain hchain2
  have heq : EqOn (c ∘ f ∘ l) b (Icc 0 1) := fun t ht => (congrArg c (hproj ht)).trans (c.right_inv (hb t ht))
  have hsame := mfderivWithin_congr (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,F)) heq (heq hmem)
  have hd : HasDerivAt b (a • v) 0 := by
    simpa [b] using (hasDerivAt_id (0:ℝ)).smul_const (a • v) |>.const_add p
  rw [hchain2,hchain,mfderivWithin_eq_fderivWithin,hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin hud] at hsame
  have hc := mfderiv_extChartAt_self (I := 𝓘(ℝ,F)) (x := f (l 0))
  change mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c _ = _ at hc
  rw [hc] at hsame
  let w := mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,E) l (Icc 0 1) 0 1
  have hval := DFunLike.congr_fun hsame 1
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f (l 0) w = (1 : ℝ) • (a • v) at hval
  rw [one_smul] at hval
  refine ⟨a⁻¹ • w, ?_⟩
  rw [map_smul,hval]; exact inv_smul_smul₀ ha.ne' v
