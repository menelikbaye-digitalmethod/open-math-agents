import OMAStatements.S_mo_434817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434817.main := by
  rintro a c ha hc hne ⟨b, hb⟩
  have h := hb (fun x => x*x) (contDiff_id.mul contDiff_id) 0
  have hd : deriv (fun x : ℝ => x*x) = fun x => x+x := by
    funext x
    simpa using ((hasDerivAt_id x).mul (hasDerivAt_id x)).deriv
  rw [hd] at h
  have hdd : deriv (fun x : ℝ => x+x) 0 = 1+1 := by
    simpa using ((hasDerivAt_id (0:ℝ)).add (hasDerivAt_id 0)).deriv
  rw [hdd] at h
  field_simp [ne_of_gt ha, ne_of_gt hc] at h
  exact hne (by linarith)
