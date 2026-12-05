import OMAStatements.S_mo_476847

-- Credit: @Oceanswave
/-! Direct proof of `mo-476847`: for `n = 2` and `ℓ = 1`, both the symmetric pair
`p₀ = (3/4, 3/4), q₀ = (1/4, 1/4)` and the asymmetric pair `p = (1, 1/2), q = (1/2, 0)` are
feasible and achieve the same `ℓ¹` distance `1`, refuting uniqueness of the minimizer. -/

open OMA.S_mo_476847

theorem OMA.solution : type_of% @OMA.S_mo_476847.main := by
  intro h
  have hdist : ∀ p q : Fin 2 → ℝ, distance p q =
      ∑ a : Bool, ∑ b : Bool, |mass p ![a, b] - mass q ![a, b]| := fun p q => by
    unfold distance
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp (fun x => |mass p x - mass q x|),
      Fintype.sum_prod_type]
    rfl
  have hfeas : feasible 1 (![1, 1/2] : Fin 2 → ℝ) ![1/2, 0] := by
    norm_num [feasible, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]
  obtain ⟨_,uniq⟩ := (h 2 ⟨1,rfl⟩ 1 ⟨by norm_num,by norm_num⟩).2 _ _ hfeas
  have eq := uniq (by rw [hdist,hdist]; simp [mass]; norm_num)
  have bad := congr_fun eq.1 0
  norm_num at bad
