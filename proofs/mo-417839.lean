import OMAStatements.S_mo_417839

open scoped Matrix.Norms.Operator

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

private def upper (a b c d : ℂ) : Mat := !![a, b, c; 0, a, d; 0, 0, a]

private theorem upperMul (a b c d e f g h : ℂ) :
    upper a b c d * upper e f g h =
      upper (a*e) (a*f+b*e) (a*g+b*h+c*e) (a*h+d*e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_three]

private def alg : Subalgebra ℂ Mat where
  carrier := {x | ∃ a b c d : ℂ, x = upper a b c d}
  algebraMap_mem' a := by
    refine ⟨a,0,0,0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, Matrix.algebraMap_matrix_apply]
  zero_mem' := ⟨0,0,0,0,by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  one_mem' := ⟨1,0,0,0,by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    refine ⟨a+e,b+f,c+g,d+h,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    exact ⟨_,_,_,_,upperMul ..⟩

private def entry (a b c d : ℂ) : alg := ⟨upper a b c d, a,b,c,d,rfl⟩

private theorem entryUnit (x : alg) (hx : x.val 0 0 ≠ 0) : IsUnit x := by
  obtain ⟨a,b,c,d,he⟩ := x.property
  have ha : a ≠ 0 := by simpa [he, upper] using hx
  let y := entry (1/a) (-b/a^2) ((b*d-a*c)/a^3) (-d/a^2)
  refine ⟨⟨x,y,?_,?_⟩,rfl⟩
  · apply Subtype.ext
    change x.val * upper _ _ _ _ = (1 : Mat)
    rw [he, upperMul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upper, Matrix.one_apply] <;> field_simp [ha] <;> ring
  · apply Subtype.ext
    change upper _ _ _ _ * x.val = (1 : Mat)
    rw [he, upperMul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upper, Matrix.one_apply] <;> field_simp [ha] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_417839.main := by
  classical
  have : FiniteDimensional ℂ alg :=
    FiniteDimensional.of_injective alg.val.toLinearMap Subtype.val_injective
  refine ⟨alg, inferInstance, ⟨inferInstance⟩, ?_, ?_, ?_⟩
  · exact completeSpace_coe_iff_isComplete.2 alg.toSubmodule.complete_of_finiteDimensional
  · refine ⟨entry 0 1 0 0, entry 0 0 0 1, ?_⟩
    intro e
    have f := congrArg (fun m : alg => m.val 0 2) e
    change (upper 0 1 0 0 * upper 0 0 0 1) 0 2 =
      (upper 0 0 0 1 * upper 0 1 0 0) 0 2 at f
    norm_num [upperMul, upper] at f
    change (1 : ℂ) = 0 at f
    exact one_ne_zero f
  · intro x
    by_cases hx : x.val 0 0 = 0
    · right
      have rad : x ∈ Ideal.jacobson (⊥ : Ideal alg) := by
        apply Ideal.mem_jacobson_iff.mpr
        intro y
        have hu : IsUnit (y*x+1) := by
          apply entryUnit
          obtain ⟨a,b,c,d,ex⟩ := x.property
          obtain ⟨e,f,g,h,ey⟩ := y.property
          change ((y.val*x.val) 0 0 + 1 : ℂ) ≠ 0
          rw [ey, ex, upperMul]
          have ha : a = 0 := by simpa [ex, upper] using hx
          simp [upper, ha]
        obtain ⟨z,hz⟩ := hu.exists_left_inv
        refine ⟨z, ?_⟩
        rw [mul_add, mul_one, ← mul_assoc] at hz
        simp [hz]
      intro J hJ
      exact (show Ideal.jacobson (⊥ : Ideal alg) ≤ J from
        sInf_le ⟨bot_le, Ideal.isMaximal_def.mpr hJ⟩) rad
    · exact Or.inl (entryUnit x hx)
