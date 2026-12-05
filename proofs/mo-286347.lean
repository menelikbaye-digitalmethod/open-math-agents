import OMAStatements.S_mo_286347

/-- Complex multiplication in the real basis (1,i), viewed over the complex numbers. -/
theorem OMA.solution : type_of% @OMA.S_mo_286347.main := by
  let f : ℂ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun z => !![(z.re : ℂ), -(z.im : ℂ); (z.im : ℂ), (z.re : ℂ)]
      map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_add' := by
        intro z w; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_mul' := by
        intro z w; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring }
  refine ⟨ℂ, inferInstance, inferInstance, 2, f, f.injective, Complex.I, ?_⟩
  intro h
  have eq := h (i := 1) (j := 0) (by decide)
  simp [f] at eq
