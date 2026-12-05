import OMAStatements.S_arxiv_2601_16944

open MvPolynomial
open OMA.S_arxiv_2601_16944

private def swapParams : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem swap_zero : swapParams 0 = 0 := by decide
private theorem swap_one : swapParams 1 = 2 := by decide
private theorem swap_two : swapParams 2 = 1 := by decide

private theorem familySymmetry {K : Type} [Field K] (α : K) :
    rename swapParams (homogeneousQuintic α) = homogeneousQuintic α := by
  simp [homogeneousQuintic, swap_zero, swap_one, swap_two]
  ring

private theorem coefficientSymmetry {K : Type} [Field K] (α : K) (m r s t : ℕ) :
    ((homogeneousQuintic α) ^ m).coeff (monomialExponents r s t) =
      ((homogeneousQuintic α) ^ m).coeff (monomialExponents r t s) := by
  have hSwap : (monomialExponents r s t).mapDomain swapParams =
      monomialExponents r t s := by
    simp only [monomialExponents, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      swap_zero, swap_one, swap_two]
    ac_rfl
  calc
    _ = (rename swapParams ((homogeneousQuintic α) ^ m)).coeff
          ((monomialExponents r s t).mapDomain swapParams) :=
      (coeff_rename_mapDomain swapParams swapParams.injective _ _).symm
    _ = _ := by rw [map_pow, familySymmetry, hSwap]

private theorem hasseCoeff {K : Type} [Field K] (p : ℕ) (α : K) (j : Fin 2) (i : ℕ) :
    (partialHasse p α j).coeff i =
      if i ≤ hasseDegree p j then
        entryCoeff p α j i / entryCoeff p α j (hasseDegree p j)
      else 0 := by
  classical
  simp [partialHasse, Polynomial.coeff_monomial, eq_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_16944.main := by
  intro p _ _ _ K _ _ α _ j
  ext i
  rw [Polynomial.coeff_reflect]
  by_cases hi : i ≤ hasseDegree p j
  · rw [Polynomial.revAt_le hi, hasseCoeff, hasseCoeff, if_pos hi,
      if_pos (Nat.sub_le _ _)]
    congr 1
    unfold entryCoeff
    rw [Nat.sub_sub_self hi]
    exact coefficientSymmetry α _ _ _ _
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]
