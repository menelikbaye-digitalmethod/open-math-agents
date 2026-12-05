import OMAStatements.S_mo_389798
import Mathlib
open Set Filter Topology OMA.S_mo_389798
private def F (x : ℝ) := max x (2*x)
private lemma leftF {x : ℝ} (h : x < 0) : F =ᶠ[𝓝 x] id := by filter_upwards [gt_mem_nhds h] with y hy; exact max_eq_left (by linarith)
private lemma rightF {x : ℝ} (h : 0 < x) : F =ᶠ[𝓝 x] (fun y => 2*y) := by filter_upwards [lt_mem_nhds h] with y hy; exact max_eq_right (by linarith)
private lemma semiF : SemiAnalytic F := by
 intro a
 have h1 (x : ℝ × ℝ) : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) x := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt x
 have h2 (x : ℝ × ℝ) : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) x := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt x
 refine ⟨univ, Filter.univ_mem, _, Signs.conj (Signs.conj (Signs.negation (Signs.pos (fun q : ℝ × ℝ => q.1-q.2) (by intro x _; fun_prop))) (Signs.negation (Signs.pos (fun q : ℝ × ℝ => 2*q.1-q.2) (by intro x _; fun_prop)))) (Signs.negation (Signs.conj (Signs.pos (fun q : ℝ × ℝ => q.2-q.1) (by intro x _; fun_prop)) (Signs.pos (fun q : ℝ × ℝ => q.2-2*q.1) (by intro x _; fun_prop)))), ?_⟩
 intro q _; change q.2 = max q.1 (2*q.1) ↔ ((¬ 0 < q.1-q.2) ∧ (¬ 0 < 2*q.1-q.2)) ∧ ¬ (0 < q.2-q.1 ∧ 0 < q.2-2*q.1); grind
private lemma singletonC {x : ℝ} {A : ℝ →L[ℝ] ℝ} (ha : ∀ᶠ y in 𝓝 x, fderiv ℝ F y = A) (hd : DifferentiableAt ℝ F x) : clarke F x = {A} := by
 have he : {g | ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 x) ∧ (∀ i, DifferentiableAt ℝ F (u i)) ∧ Tendsto (fun i => fderiv ℝ F (u i)) atTop (𝓝 g)} = {A} := by
  ext g; constructor
  · rintro ⟨u,hu,_,hg⟩; exact tendsto_nhds_unique hg (tendsto_const_nhds.congr' (EventuallyEq.symm (hu.eventually ha)))
  · rintro rfl; exact ⟨fun _ => x,tendsto_const_nhds,fun _ => hd,by simp [ha.self_of_nhds]⟩
 simp [clarke, he]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389798.main) := by
 intro H
 have hf : {x | F x ≤ 0} = Iic 0 := by ext x; simp [F]; intro h; linarith
 have hl : LocallyLipschitz F := by
  unfold F
  simpa [two_mul] using ((LipschitzWith.id (α := ℝ)).max (LipschitzWith.id.add LipschitzWith.id)).locallyLipschitz
 obtain ⟨L,hL,h⟩ := H ℝ F hl semiF (hf ▸ isClosed_Iic) (by rw [hf, compl_Iic]; intro x hx; exact (by fun_prop : AnalyticAt ℝ (fun y : ℝ => 2*y) x).congr (rightF hx).symm) (by rw [hf, interior_Iic]; intro x hx; exact analyticAt_id.congr (leftF hx).symm) (Icc (-1) 1) (convex_Icc ..) isCompact_Icc
 obtain ⟨d,hd,hh⟩ := h 0 (by norm_num)
 obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (lt_min hd zero_lt_one) (by positivity : 0 < 1/(2*L)))
 obtain ⟨⟨htd,ht1⟩,htL⟩ := lt_min_iff.mp ht' |>.imp_left lt_min_iff.mp
 have hi := hh (-t) (by simp [Metric.mem_ball, abs_of_pos ht, ht1.le, htd]; linarith) t (by simp [Metric.mem_ball, abs_of_pos ht, ht1.le, htd]; linarith) (by linarith)
 let A := ContinuousLinearMap.id ℝ ℝ
 have h1 {y : ℝ} (hy : y < 0) : HasFDerivAt F A y := (hasFDerivAt_id y).congr_of_eventuallyEq (leftF hy)
 have h2 {y : ℝ} (hy : 0 < y) : HasFDerivAt F ((2:ℝ) • A) y := ((hasFDerivAt_id y).const_smul (2:ℝ)).congr_of_eventuallyEq (rightF hy)
 rw [singletonC (A := A) (by filter_upwards [gt_mem_nhds (by linarith : -t < 0)] with y hy; exact (h1 hy).fderiv) (h1 (by linarith)).differentiableAt, singletonC (A := (2:ℝ) • A) (by filter_upwards [lt_mem_nhds ht] with y hy; exact (h2 hy).fderiv) (h2 ht).differentiableAt] at hi
 simp [two_smul, A, Real.norm_eq_abs, abs_of_nonpos (by linarith : -t-t ≤ 0)] at hi
 have := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp htL
 linarith
