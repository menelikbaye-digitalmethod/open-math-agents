import OMAStatements.S_mo_144709

-- Counterexample: vertex 0 isolated plus a triangle on 1,2,3, f i = 1/(i+1), uniform weight 1/4 gives 25/48 > 1/2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144709.main) := fun h => by
  rcases h 4 four_pos (.mk fun u v => u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v) (fun i => 1/(i+1)) fun _ => by positivity with
    ⟨i, h⟩ | ⟨i, j, _, h⟩ <;>
  have := h 4⁻¹ ⟨by simp, by simp, by simp [mul_inv_le_iff₀]; norm_num; decide⟩ <;>
  fin_cases i <;> (try fin_cases j) <;> norm_num [Fin.sum_univ_succ] at *
