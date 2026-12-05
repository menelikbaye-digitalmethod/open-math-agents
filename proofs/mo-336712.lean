import OMAStatements.S_mo_336712

open OMA.S_mo_336712

private lemma entry {F : Type} [Field F] {A : Matrix (Fin 3) (Fin 3) F}
    (h : A^2 = target F) : A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 0 0 = A 2 2 := by
  have comm : A * target F = target F * A := by rw [← h]; noncomm_ring
  have h₁ := congrFun (congrFun comm 1) 2
  have h₂ := congrFun (congrFun comm 0) 0
  have h₃ := congrFun (congrFun comm 0) 1
  have h₄ := congrFun (congrFun comm 0) 2
  simp [target, Matrix.mul_apply, Fin.sum_univ_three] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂.symm,h₃.symm,h₄⟩

theorem OMA.solution : type_of% @OMA.S_mo_336712.main := by
  intro F _ A
  constructor
  · intro h
    obtain ⟨h10,h20,h21,ht⟩ := entry h
    have a := congrFun (congrFun h 0) 0
    have b := congrFun (congrFun h 1) 1
    have c := congrFun (congrFun h 0) 2
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, target, h10,h20,h21] at a b c
    have h00 : A 0 0 = 0 := by simpa using a
    have h11 : A 1 1 = 0 := by simpa using b
    have h22 : A 2 2 = 0 := ht ▸ h00
    simp [h00,h22] at c
    let u : Fˣ := ⟨A 0 1,A 1 2,c,by simpa [mul_comm] using c⟩
    refine ⟨(u,A 0 2), ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [root,u,h10,h20,h21,h00,h11,h22]
    · rintro ⟨v,z⟩ hv
      have e := congrFun (congrFun hv 0) 1
      have f := congrFun (congrFun hv 0) 2
      exact Prod.ext (Units.ext e.symm) f.symm
  · rintro ⟨⟨u,z⟩,rfl,_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [root, target, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
