import OMAStatements.S_mo_390802

open OMA.S_mo_390802

private noncomputable def L (s : ℝ) : Mat 2 3 :=
  !![1, Real.cos s, Real.sin s; 0, 1, 1]

private noncomputable def A (s : ℝ) : Mat 3 3 :=
  1 + (L s).transpose * L s

private noncomputable def V (s : ℝ) : Mat 3 2 :=
  !![1, 0; 0, Real.cos s; 0, Real.sin s]

private theorem basis_ok (s : ℝ) : lanczosBasis (A s) ![1,0,0] (V s) := by
  refine ⟨by norm_num [Matrix.cons_val_two, Fin.sum_univ_three], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Matrix.cons_val_two, Fin.sum_univ_three, Matrix.one_apply, ← sq,
        add_comm, Real.sin_sq_add_cos_sq]
  · intro j hj a
    have : j = 0 := Fin.ext hj
    subst j
    fin_cases a <;> rfl
  · intro j hj
    have : j = 0 := Fin.ext (by omega)
    subst j
    refine ⟨fun _ => 2, 1, by norm_num, ?_⟩
    intro a
    fin_cases a <;>
      norm_num [A,L,V,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply,
        Matrix.cons_val_two, Fin.sum_univ_three,Fin.sum_univ_two,show Finset.Iic (0 : Fin 2) = {0} from Finset.Iic_bot]

private theorem hdiag (s : ℝ) : ((V s).transpose * A s * V s) 1 1 =
    2 + (Real.cos s + Real.sin s)^2 := by
  simp [V,A,L,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,Matrix.cons_val_two, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq s, congrArg (fun x : ℝ => x^2) (Real.sin_sq_add_cos_sq s)]

private theorem hd : HasDerivAt (fun s => 2 + (Real.cos s + Real.sin s)^2) 2 0 := by
  simpa using ((((Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)).pow 2).const_add 2)

private theorem hsingle (s : ℝ) : A s 1 1 = 2 + Real.cos s ^ 2 := by
  simp [A,L,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two]
  ring

private theorem hd₁ : HasDerivAt (fun s => 2 + Real.cos s ^ 2) 0 0 := by
  simpa using (((Real.hasDerivAt_cos 0).pow 2).const_add 2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390802.main) := by
  classical
  intro h
  have hA (s : ℝ) : (A s).PosDef := by
    apply Matrix.PosDef.one.add_posSemidef
    simpa using Matrix.posSemidef_conjTranspose_mul_self (L s)
  have hdA (a b : Fin 3) : DifferentiableAt ℝ (fun s => A s a b) 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [A,L,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two] <;> fun_prop
  have hdV (a : Fin 3) (j : Fin 2) : DifferentiableAt ℝ (fun s => V s a j) 0 := by
    fin_cases a <;> fin_cases j <;> simp [V] <;> fun_prop
  have hbad := h 3 2 ![1,0,0] A V 0 (Filter.Eventually.of_forall fun s => ⟨hA s,basis_ok s⟩) hdA hdV 1 1
  simp only [hdiag, hd.deriv] at hbad
  simpa [V,Matrix.mul_apply,Matrix.cons_val_two, Fin.sum_univ_three,hsingle,hd₁.deriv] using hbad
