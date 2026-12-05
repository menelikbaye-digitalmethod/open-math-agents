import OMAStatements.S_mo_81628

theorem OMA.solution : type_of% @OMA.S_mo_81628.main := by
  intro hall
  have hrad := hall (ZMod 2) (ZMod 2) (AddMonoidAlgebra (ZMod 2) (ZMod 2))
    (AddMonoidAlgebra.grade (ZMod 2)) ⊥ (Ideal.IsHomogeneous.bot (AddMonoidAlgebra.grade (ZMod 2)))
  let z : AddMonoidAlgebra (ZMod 2) (ZMod 2) :=
    AddMonoidAlgebra.single (0 : ZMod 2) (1 : ZMod 2) +
    AddMonoidAlgebra.single (1 : ZMod 2) (1 : ZMod 2)
  have hz2 : z ^ 2 = 0 := by
    rw [sq]
    dsimp only [z]
    rw [add_mul, mul_add, mul_add,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    have h00 : (0 : ZMod 2) + 0 = 0 := by decide
    have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    have h10 : (1 : ZMod 2) + 0 = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h00, h01, h10, h11, mul_one]
    have hcomm :
      (AddMonoidAlgebra.single (0 : ZMod 2) (1 : ZMod 2) +
        AddMonoidAlgebra.single (1 : ZMod 2) (1 : ZMod 2)) +
      (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ZMod 2) +
        AddMonoidAlgebra.single (0 : ZMod 2) (1 : ZMod 2)) =
      (AddMonoidAlgebra.single (0 : ZMod 2) (1 : ZMod 2) +
        AddMonoidAlgebra.single (0 : ZMod 2) (1 : ZMod 2)) +
      (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ZMod 2) +
        AddMonoidAlgebra.single (1 : ZMod 2) (1 : ZMod 2)) := by abel
    rw [hcomm, ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add, h11,
      AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero, add_zero]
  have hzrad : z ∈ (⊥ : Ideal (AddMonoidAlgebra (ZMod 2) (ZMod 2))).radical :=
    ⟨2, by rw [hz2]; exact Ideal.zero_mem _⟩
  have hmem0 :
      (DirectSum.decompose (AddMonoidAlgebra.grade (ZMod 2) :
        ZMod 2 → Submodule (ZMod 2) (AddMonoidAlgebra (ZMod 2) (ZMod 2))) z 0 :
        AddMonoidAlgebra (ZMod 2) (ZMod 2)) ∈
      (⊥ : Ideal (AddMonoidAlgebra (ZMod 2) (ZMod 2))).radical :=
    (Ideal.IsHomogeneous.mem_iff (AddMonoidAlgebra.grade (ZMod 2)) hrad).mp hzrad 0
  have hcomp :
      (DirectSum.decompose (AddMonoidAlgebra.grade (ZMod 2) :
        ZMod 2 → Submodule (ZMod 2) (AddMonoidAlgebra (ZMod 2) (ZMod 2))) z 0 :
        AddMonoidAlgebra (ZMod 2) (ZMod 2)) = 1 := by
    dsimp only [z]
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      AddMonoidAlgebra.grade.decompose_single, AddMonoidAlgebra.grade.decompose_single,
      DirectSum.of_eq_same, DirectSum.of_eq_of_ne (1 : ZMod 2) (0 : ZMod 2) _ (by decide),
      Submodule.coe_zero, add_zero]
    exact AddMonoidAlgebra.one_def.symm
  rw [hcomp] at hmem0
  obtain ⟨n, hn⟩ := hmem0
  rw [one_pow, Submodule.mem_bot] at hn
  have h10 := congr_arg (fun f : AddMonoidAlgebra (ZMod 2) (ZMod 2) => f.coeff (0 : ZMod 2)) hn
  rw [AddMonoidAlgebra.coeff_one_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h10
  exact one_ne_zero h10
