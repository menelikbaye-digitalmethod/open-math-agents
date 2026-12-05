import OMAStatements.S_mo_368264
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_368264.main := by
  refine ⟨3, X ^ 3 + X, ![0, Complex.I, -Complex.I], by norm_num, ?_, ?_, ?_,
    MvPolynomial.X 1, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Complex.ext_iff] <;> norm_num at h
  · simp only [Fin.prod_univ_three, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, sub_zero, map_neg, sub_neg_eq_add]
    have h : (X - C Complex.I) * (X + C Complex.I) = X ^ 2 + 1 := by
      have hc : C Complex.I ^ 2 = -1 := by rw [← C_pow, Complex.I_sq, C_neg, C_1]
      linear_combination (-1 : ℂ[X]) * hc
    linear_combination (-X : ℂ[X]) * h
  · intro h
    have hI : Complex.I ∈ IntermediateField.adjoin ℚ (Set.range ![0, Complex.I, -Complex.I]) :=
      IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
    rw [h, IntermediateField.mem_bot] at hI
    obtain ⟨q, hq⟩ := hI
    have := congrArg Complex.im hq
    simp at this
  · unfold OMA.S_mo_368264.IsResolvent
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_one]
    apply le_antisymm
    · exact IntermediateField.adjoin.mono _ _ _ (by
        rintro _ rfl; exact ⟨1, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hI : Complex.I ∈ IntermediateField.adjoin ℚ {Complex.I} :=
        IntermediateField.mem_adjoin_simple_self _ _
      fin_cases i
      · exact zero_mem _
      · exact hI
      · exact neg_mem hI
  · intro h
    have := @h 1 (Equiv.swap 0 2) (by
      simp [OMA.S_mo_368264.conjValue, Equiv.swap_apply_of_ne_of_ne])
    have h2 := congrArg (fun s : Equiv.Perm (Fin 3) => s 0) this
    simp [Equiv.swap_apply_left] at h2
