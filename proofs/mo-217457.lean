import OMAStatements.S_mo_217457

open OMA.S_mo_217457 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217457.main) := fun h => by
  let L : PMF Claims := (PMF.uniformOfFintype Bool).map fun x => (if x then 1 else 0, 0, 0)
  have ht : mass L total 0 = 2⁻¹ := by simp [mass, L, PMF.map_comp, PMF.map_apply, total, Function.comp_def, tsum_fintype]
  have h2 : mass L (fun v => v.2.1) 0 = 1 := by
    simpa [mass, L, PMF.map_comp] using (show (PMF.uniformOfFintype Bool).map (Function.const Bool 0) 0 = 1 by simp)
  have h3 : mass L (fun v => v.2.2) 0 = 1 := by
    simpa [mass, L, PMF.map_comp] using (show (PMF.uniformOfFintype Bool).map (Function.const Bool 0) 0 = 1 by simp)
  have key := (h L (by rw [ht]; norm_num) (by rw [ht]; norm_num) 0).1.2
  simp [detAt, S_mo_217457.alpha, S_mo_217457.beta, seq, h2, h3] at key
