import OMAStatements.S_mo_287724

open OMA.S_mo_287724 Polynomial
open scoped BigOperators

private abbrev Perm₂ := Equiv.Perm (Fin 2)

private def swap₂ : Perm₂ := Equiv.swap 0 1

private theorem sum_perm₂ {A : Type*} [AddCommMonoid A] (f : Perm₂ → A) :
    ∑ σ, f σ = f 1 + f swap₂ := by
  classical
  have hne : (1 : Perm₂) ≠ swap₂ := by
    intro h
    have := congrArg (fun σ : Perm₂ => σ 0) h
    simp [swap₂] at this
  have hu : (Finset.univ : Finset Perm₂) = {1, swap₂} := by
    symm
    apply Finset.eq_univ_of_card
    simp [hne, Fintype.card_perm]
  simp [hu, hne]

private noncomputable def M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

private theorem charpoly_M₂ : M₂.charpoly = (X - 1) * (X + 1) := by
  simp [M₂, Matrix.charpoly_diagonal, Fin.prod_univ_two]

private theorem expected_at_two : (expectedCharpoly 2 M₂).eval 2 = 2 := by
  classical
  unfold expectedCharpoly
  rw [← (finTwoArrowEquiv Perm₂).symm.sum_comp]
  simp only [Fintype.sum_prod_type, sum_perm₂, finTwoArrowEquiv_symm_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (1 : Perm₂).symm = 1 := rfl
  norm_num [h1, Polynomial.eval_smul, Fintype.card_fun, Fintype.card_perm, Nat.factorial,
    Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two,
    Matrix.diag, permConjugate, Matrix.submatrix_apply, Matrix.add_apply,
    M₂, swap₂, Matrix.diagonal]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287724.main) := by
  intro h
  have hid := h 2 (by decide) (by decide) M₂ (Matrix.isSymm_diagonal _)
    (by simpa using charpoly_M₂) (X + 1) charpoly_M₂ 2 (by decide)
  have hev := congrArg (fun q : ℝ[X] => q.eval 2) hid
  change (expectedCharpoly 2 M₂).eval 2 = _ at hev
  rw [expected_at_two] at hev
  norm_num at hev
