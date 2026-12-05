import OMAStatements.S_mo_407421
import Mathlib
open OMA.S_mo_407421
open scoped ContDiff
noncomputable section
private def m : MetricCoeffs := ![fun _ => -1, fun z => 1 + z^2, fun _ => 1]
private lemma de (z : ℝ) : deriv (fun x : ℝ => 1 + x^2) z = 2*z := by
  convert ((hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id z).pow 2)).deriv using 1 <;> simp
private lemma symbols (k i j : I) : G m k i j = fun z => if k=1 ∧ (i=1 ∧ j=2 ∨ i=2 ∧ j=1) then z/(1+z^2) else if k=2 ∧ i=1 ∧ j=1 then -z else 0 := by
  funext z
  fin_cases k <;> fin_cases i <;> fin_cases j <;> unfold G D entry m <;> simp [Fin.isValue,de] <;> field_simp <;> ring
private lemma flat (k i j : I) : G m k i j 0 = 0 := by simp [symbols]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407421.main) := by
  intro claim
  have sm (i : I) : ContDiff ℝ ∞ (m i) := by fin_cases i <;> dsimp [m] <;> fun_prop
  have h := claim m (fun _ => 1) sm (by intro z; simp [m]; positivity) contDiff_const (by simp) ⟨0, by simp [flat]⟩ (by simp [flat])
  simp only [one_mul] at h
  have a : (2:I) ≠ 0 := by decide
  have b : (2:I) ≠ 1 := by decide
  have d : m 2 0 = 1 := rfl
  let v : V := fun i => if i = 0 ∨ i = 1 then 1 else 0
  have hv : nullTan m v := by
    constructor
    · simp [v,a,b]
    · norm_num [v,m,Fin.sum_univ_three,a,b]
  have bad := h (by simp [flat]) v hv
  change curv m v = 0 at bad
  have dg : deriv (fun z : ℝ => z / (1+z^2)) 0 = 1 := by
    convert ((hasDerivAt_id (0:ℝ)).div ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).pow 2)) (by norm_num)).deriv using 1 <;> norm_num
  simp only [curv,Fin.sum_univ_three,flat,D,symbols] at bad
  norm_num [a,b,Ne.symm a,Ne.symm b,v,d,dg,m] at bad
  simp_all
