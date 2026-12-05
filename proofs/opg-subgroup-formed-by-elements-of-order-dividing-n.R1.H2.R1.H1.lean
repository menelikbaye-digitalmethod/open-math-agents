import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1.H1 := by
  intro G _ _ n _ _ _ _ hcomm
  let f : G →* G :=
    { toFun := fun x => x ^ n
      map_one' := one_pow n
      map_mul' := fun a b => Commute.mul_pow (hcomm a b) n }
  exact ⟨f.ker, fun _ => MonoidHom.mem_ker⟩
