import OMAStatements.S_mo_408084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408084.main := by
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  refine ⟨L, (0, 1), L.contDiff, ?_, ?_, ?_, ?_, ?_⟩
  · exact isEmbedding_graph (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · intro x a b h
    simpa [L] using congrArg Prod.fst (show L a = L b by simpa only [L.fderiv] using h)
  · intro x w
    simp [L, ContinuousLinearMap.fderiv]
  · norm_num
  · intro x ε hε hmem
    rcases hmem with ⟨w, hw⟩
    have h := congrArg Prod.snd hw
    have hz : (0 : ℝ) = ε := by
      simpa [L, ContinuousLinearMap.fderiv] using h
    linarith
