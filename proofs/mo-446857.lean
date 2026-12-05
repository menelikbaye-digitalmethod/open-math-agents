import OMAStatements.S_mo_446857
import Mathlib
open OMA.S_mo_446857 Real
noncomputable section
private def F (s t : ℝ) : V := ![s*cos t,s*sin t,t]
private def U (_s t : ℝ) : V := ![cos t,sin t,0]
private def W (s t : ℝ) : V := ![-s*sin t,s*cos t,1]
private def B (_s t : ℝ) : V := ![-sin t,cos t,0]
private def C (s t : ℝ) : V := ![-s*cos t,-s*sin t,0]
private theorem sm : ContDiff ℝ ⊤ (Function.uncurry F) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [F, Function.uncurry] <;> fun_prop
private theorem emb : Topology.IsEmbedding (Function.uncurry F) := by
  let g (p : V) : ℝ × ℝ := (p 0 * cos (p 2) + p 1 * sin (p 2), p 2)
  apply Function.LeftInverse.isEmbedding (f := g)
  · intro ⟨s,t⟩
    simp [g,F,Function.uncurry]
    linear_combination s * sin_sq_add_cos_sq t
  · unfold g
    fun_prop
  · exact sm.continuous
private theorem patch : MinimalPatch F U W (fun _ _ => 0) B C := by
  refine ⟨sm,emb,?_⟩
  intro s t
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [F,U] <;> first | simpa using (hasDerivAt_id s).mul_const (cos t) | simpa using (hasDerivAt_id s).mul_const (sin t) | apply hasDerivAt_const
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [F,W] <;> first | simpa using (hasDerivAt_cos t).const_mul s | simpa using (hasDerivAt_sin t).const_mul s | apply hasDerivAt_id
  · exact hasDerivAt_const ..
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [U,B] <;> first | apply hasDerivAt_cos | apply hasDerivAt_sin | apply hasDerivAt_const
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [W,C] <;> first | simpa using (hasDerivAt_sin t).const_mul (-s) | simpa using (hasDerivAt_cos t).const_mul s | apply hasDerivAt_const
  · simp [U,W,dot]
    have h := sin_sq_add_cos_sq t
    linear_combination -((s*sin t)^2+(s*cos t)^2+1)*h + sq_nonneg (s*sin t) + sq_nonneg (s*cos t) + (zero_lt_one : (0:ℝ)<1)
  · intro n hn _
    simp [U,W,C,dot] at hn ⊢
    linear_combination -(s*(cos t^2 + sin t^2))*hn
 theorem OMA.solution : type_of% @OMA.S_mo_446857.main := by
  refine ⟨F,U,W,_,B,C,patch,lift (U 0 0),0,0,0,π/2,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have := congrArg (fun p : A => p 0) h
    simpa [lift,U] using this
  · intro h
    have := congrArg (fun p : A => p 2) h
    simp [lift,F] at this
    linarith [pi_pos]
  · simp [F,U,dot4,lift]
  · simp [F,U,dot4,lift]
  · apply Submodule.subset_span
    simp
  · simp [U,dot4,lift]
  · simp [U,W,dot4,lift]
