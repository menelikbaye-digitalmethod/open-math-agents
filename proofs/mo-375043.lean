import OMAStatements.S_mo_375043
import Mathlib
open Set Filter Topology
open OMA.S_mo_375043
theorem OMA.solution : type_of% @OMA.S_mo_375043.main := by
 intro c h0 hd ⟨V,hV,hEq⟩
 have hc := (hV 0 h0).continuousAt (c.open_source.mem_nhds h0)
 have hs : ∀ᶠ p in 𝓝 (0:P), p ∈ c.source := c.open_source.mem_nhds h0
 have hev : ∀ᶠ p in 𝓝 (0:P), p ∈ c.source ∧ ‖V p‖ < ‖V 0‖ + 1 := hs.and (hc.norm.eventually_lt continuousAt_const (by linarith))
 obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hev
 let a := r/2
 have ha : 0 < a := by dsimp [a]; linarith
 have rect (x y : ℝ) (hx : x ∈ Icc 0 a) (hy : |y| ≤ a) : (x,y) ∈ c.source ∧ ‖V (x,y)‖ < ‖V 0‖+1 := hball (a := (x,y)) (by
   rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]; change |x| < r ∧ |y| < r; rw [abs_of_nonneg hx.1]; dsimp [a] at *; constructor <;> linarith [hx.2])
 have est (y : ℝ) (hy : y < 0) (hy' : |y| ≤ a) : ‖c (a,y) - c (0,y)‖ ≤ (|y| * (‖V 0‖ + 1)) * ‖a - 0‖ := by
   have der (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivAt (fun t => c (t,y)) (fderiv ℝ c (x,y) (1,0)) x := by
     exact (hd (x,y) (rect x y hx hy').1 hy).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
   apply Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => c (t,y)) (s := Icc 0 a) (fun x hx => (der x hx).differentiableAt) _ (convex_Icc ..) (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le)
   intro x hx
   rw [(der x hx).deriv]
   have he := hEq (x,y) (rect x y hx hy').1 hy
   simp only [map_smul] at he
   have hn : fderiv ℝ c (x,y) (1,0) = |y| • V (x,y) := by rw [he, smul_smul]; simp [ne_of_lt hy]
   rw [hn, norm_smul, Real.norm_eq_abs, abs_abs]; exact mul_le_mul_of_nonneg_left (rect x y hx hy').2.le (abs_nonneg y)
 have mem (x : ℝ) (hx : x ∈ Icc 0 a) := (rect x 0 hx (by simpa using ha.le)).1
 have lim (x : ℝ) (hx : x ∈ Icc 0 a) : ContinuousAt (fun y : ℝ => c (x,y)) 0 := (c.continuousAt (mem x hx)).comp (continuousAt_const.prodMk continuousAt_id)
 have ev : ∀ᶠ y in 𝓝[<] (0:ℝ), ‖c (a,y) - c (0,y)‖ ≤ (|y| * (‖V 0‖ + 1)) * ‖a - 0‖ := by
   filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show -a < (0:ℝ) by linarith)).filter_mono nhdsWithin_le_nhds] with y hy hl
   exact est y hy (abs_le.mpr ⟨hl.le, (show y < 0 from hy).le.trans ha.le⟩)
 have hL : ContinuousAt (fun y : ℝ => ‖c (a,y) - c (0,y)‖) 0 := ((lim a (right_mem_Icc.mpr ha.le)).sub (lim 0 (left_mem_Icc.mpr ha.le))).norm
 have hR : ContinuousAt (fun y : ℝ => (|y| * (‖V 0‖ + 1)) * ‖a - 0‖) 0 := by fun_prop
 have hh : c (a,0) = c (0,0) := by
   apply sub_eq_zero.mp; apply norm_le_zero_iff.mp
   simpa using le_of_tendsto_of_tendsto (hL.tendsto.mono_left nhdsWithin_le_nhds) (hR.tendsto.mono_left nhdsWithin_le_nhds) ev
 exact ha.ne' (congrArg Prod.fst (c.injOn (mem a (right_mem_Icc.mpr ha.le)) h0 hh))
