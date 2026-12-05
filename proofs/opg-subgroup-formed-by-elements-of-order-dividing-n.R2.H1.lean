import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2.H1 := by
  intro G _ _ n hcomm _ _ _
  have hmul_pow : ∀ a b : G, (a * b) ^ n = a ^ n * b ^ n := fun a b =>
    Commute.mul_pow (hcomm a b) n
  refine ⟨{
    carrier := {x : G | x ^ n = 1}
    one_mem' := one_pow n
    mul_mem' := fun {a b} ha hb => by
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      rw [hmul_pow, ha, hb, one_mul]
    inv_mem' := fun {a} ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      rw [inv_pow, ha, inv_one]
  }, fun _ => Iff.rfl⟩
