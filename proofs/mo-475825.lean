import OMAStatements.S_mo_475825

open OMA.S_mo_475825

theorem OMA.solution : type_of% @OMA.S_mo_475825.main := by
  classical
  let b := Pi.basisFun ℂ (Fin 2)
  let D (a i j : Fin 2) : ℂ := delta a i * delta a j
  refine ⟨ℂ, inferInstance, Fin 2 → ℂ, inferInstance, inferInstance, inferInstance,
    2, b, D, fun _ => 1, LinearEquiv.refl ℂ _, delta, ?_⟩
  have hm (a c i : Fin 2) : b.repr (b a * b c) i = delta a i * delta c i := by
    simp [b, Pi.basisFun_apply, Pi.single_apply, delta, eq_comm]
  have hu (i : Fin 2) : b.repr 1 i = 1 := by simp [b]
  have ha (a i : Fin 2) : b.repr ((LinearEquiv.refl ℂ _) (b a)) i = delta a i := by
    simp [b, Pi.basisFun_apply, Pi.single_apply, delta, eq_comm]
  dsimp only
  simp only [hm, hu, ha]
  refine ⟨?_, ?_, ?_, 0, 1, ?_⟩
  all_goals
    simp [weakBialgebraLaws, antipodeLaws, triangularLaws, convolution, tensorMul,
      D, Fin.sum_univ_two, Fin.forall_fin_two, delta]
