import OMAStatements.S_mo_337338
import Mathlib
open OMA.S_mo_337338 Set MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_337338.main := by
  rintro ⟨K, _, h⟩
  specialize h (fun x => x) contDiff_id
  have hd : deriv (fun x : ℝ => x) = fun _ => 1 := by ext x; simp
  have hc (c : ℝ) : deriv (fun x : ℝ => x - c) = fun _ => 1 := by
    ext x
    exact ((hasDerivAt_id x).sub_const c).deriv
  have hone : OMA.S_mo_337338.sq (fun _ => 1) = 2 := by norm_num [OMA.S_mo_337338.sq, Measure.real]
  have hn (f : ℝ → ℝ) : 0 ≤ OMA.S_mo_337338.sq f := integral_nonneg (fun _ => sq_nonneg _)
  have hl : 2 ≤ sInf (range (fun c : ℝ => fullSq (fun x : ℝ => x - c))) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨c, rfl⟩
    change 2 ≤ fullSq (fun x => x - c)
    rw [fullSq, hc c, hone]
    linarith [hn (fun x : ℝ => x-c), hn (deriv (fun _ : ℝ => (1 : ℝ)))]
  rw [hd] at h
  simp [OMA.S_mo_337338.sq] at h
  linarith
