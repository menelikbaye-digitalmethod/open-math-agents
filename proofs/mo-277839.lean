import OMAStatements.S_mo_277839

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_277839.main := by
  refine ⟨fun n => n + 2, fun m _ n _ h => by simpa using h, by norm_num, fun h => ?_⟩
  obtain ⟨ε, hε⟩ := h 1 le_rfl
  have hp : OMA.S_mo_277839.signedPoly (fun n => n + 2) 1 ε = X ^ 3 + C (((ε 0 : ℤ) : ℚ)) := by
    simp [OMA.S_mo_277839.signedPoly]
  rw [hp] at hε
  have hr : IsRoot (X ^ 3 + C (((ε 0 : ℤ) : ℚ)) : ℚ[X]) (-(((ε 0 : ℤ) : ℚ))) := by
    rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;> norm_num [h0]
  have hd := degree_eq_one_of_irreducible_of_root hε hr
  rw [degree_X_pow_add_C (by norm_num)] at hd
  norm_num at hd
