import OMAStatements.S_mo_485952
import Mathlib
open MeasureTheory Set Filter OMA.S_mo_485952
private theorem splitL (l : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) : l (u,v) = u * l (1,0) + v * l (0,1) := by
 have h : (u,v) = u • ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ) := by ext <;> simp
 calc
  l (u,v) = l (u • ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ)) := congrArg l h
  _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_485952.main := by
 intro a b T L B D hB hi hD hn ha hb cB cD ci cA v j w F ⟨M,hM⟩
 have ht (s x : ℝ) : HasDerivAt (fun t => T t x) (v s x) s := by
  have h := (hB s x).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  exact h
 have hx (x : ℝ) : HasDerivAt (T 0) (j 0 x) x := (hB 0 x).comp_hasDerivAt x ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id x))
 have hw (s y : ℝ) : HasDerivAt (fun t => (T t).symm y) (w s y) s := by
  let k := deriv (fun t => (T t).symm y) s
  have hk : HasDerivAt (fun t => (T t).symm y) k s := (hi s y).hasDerivAt
  have h := (hB s ((T s).symm y)).comp_hasDerivAt s ((hasDerivAt_id s).prodMk hk)
  change HasDerivAt (fun t => T t ((T t).symm y)) _ s at h
  simp only [Equiv.apply_symm_apply] at h
  have he := h.unique (hasDerivAt_const s y)
  rw [splitL] at he
  have eq : k = w s y := by
   apply (eq_div_iff (hn s _)).2
   dsimp [v]; simp only [one_mul] at he; linarith
  rwa [← eq]
 refine ⟨hw, ?_⟩
 have hF (s x : ℝ) : HasDerivAt (fun t => A L T t x) (F s x) s := by
  have h := (hD s x).comp_hasDerivAt s ((ht s x).prodMk (hw s x))
  exact h
 have cv : Continuous (v 0) := cB.clm_apply continuous_const
 have cj : Continuous (j 0) := cB.clm_apply continuous_const
 have cw : Continuous (w 0) := (cv.comp ci).neg.div (cj.comp ci) (fun x => hn 0 _)
 have cf : Continuous (F 0) := cD.clm_apply (cv.prodMk cw)
 have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)) (Eventually.of_forall fun s => (cA s).aestronglyMeasurable) ((cA 0).intervalIntegrable a b) cf.aestronglyMeasurable (ae_of_all _ fun x hx s hs => by simpa [Real.norm_eq_abs] using hM s hs x (uIoc_subset_uIcc hx)) (intervalIntegrable_const) (ae_of_all _ fun x _ s _ => hF s x)).2
 let g := fun x => w 0 x * D 0 x (0,1)
 have cg : Continuous g := cw.mul (cD.clm_apply continuous_const)
 have ch := intervalIntegral.integral_comp_mul_deriv' (a:=a) (b:=b) (fun x _ => hx x) cj.continuousOn cg.continuousOn
 rw [ha,hb] at ch
 have hp (x : ℝ) : (g ∘ T 0) x * j 0 x = -(v 0 x * D 0 (T 0 x) (0,1)) := by
  dsimp [g,w,v,j]; simp only [Equiv.symm_apply_apply]; field_simp [hn] <;> ring
 simp_rw [hp] at ch
 let f := fun x => v 0 x * D 0 x (1,0)
 have cf' : Continuous f := cv.mul (cD.clm_apply continuous_const)
 have ct : Continuous (T 0) := continuous_iff_continuousAt.2 fun x => (hx x).continuousAt
 let q := fun x => -(v 0 x * D 0 (T 0 x) (0,1))
 have cq : Continuous q := (cv.mul ((cD.comp ct).clm_apply continuous_const)).neg
 have heq : (∫ x in a..b, (D 0 x (1,0) - D 0 (T 0 x) (0,1)) * v 0 x) = ∫ x in a..b, F 0 x := by
  calc
   _ = ∫ x in a..b, f x + q x := by apply intervalIntegral.integral_congr; intro x _; dsimp [f,q]; ring
   _ = (∫ x in a..b, f x) + ∫ x in a..b, q x := intervalIntegral.integral_add (cf'.intervalIntegrable ..) (cq.intervalIntegrable ..)
   _ = (∫ x in a..b, f x) + ∫ x in a..b, g x := by rw [← ch]
   _ = ∫ x in a..b, f x + g x := (intervalIntegral.integral_add (cf'.intervalIntegrable ..) (cg.intervalIntegrable ..)).symm
   _ = _ := by apply intervalIntegral.integral_congr; intro x _; exact (splitL _ _ _).symm
 rw [heq]
 exact hd
