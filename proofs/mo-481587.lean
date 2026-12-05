import OMAStatements.S_mo_481587

open OMA.S_mo_481587

private theorem rows : ∀ σ : Fin 2 → Fin 4, Function.Injective σ →
    ∑ τ : Fin 2 → Fin 4, (if Function.Injective τ then (-1 / 10 : ℚ) ^ hammingDist σ τ else 0)
      = 67 / 100 := by
  decide +kernel

private theorem eigenvalue : (67 / 100 : ℝ) ∈ eigs 4 2 (-1 / 10) := by
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Fin.castLEEmb (by decide))), ?_⟩
  funext σ
  have h := rows σ σ.injective
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := Function.Injective) (by simp)] at h
  have cast := congrArg (Rat.castHom ℝ)
    ((Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _).symm _ _ (fun _ => rfl)).trans h)
  norm_num [map_sum] at cast
  simpa [Matrix.mulVec, dotProduct, kernel, div_eq_mul_inv,
    Equiv.subtypeInjectiveEquivEmbedding] using cast

theorem OMA.solution : type_of% @OMA.S_mo_481587.main := by
  constructor
  · intro h
    have bad := (h 4 2 (by decide) (by decide) (-1 / 10) (by norm_num) (by norm_num)).2 eigenvalue
    norm_num at bad
  · intro h
    have lower := (h 4 3 (by decide) (by decide) (-1 / 10) (by norm_num) (by norm_num)).2
    unfold f at lower
    by_cases b : BddBelow (eigs 4 2 (-1 / 10))
    · exact (csInf_le b eigenvalue).not_gt (lt_trans (by norm_num) lower)
    · rw [Real.sInf_of_not_bddBelow b] at lower
      norm_num at lower
