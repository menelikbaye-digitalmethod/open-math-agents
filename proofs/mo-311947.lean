import OMAStatements.S_mo_311947
import Mathlib
open OMA.S_mo_311947 MvPolynomial
private lemma exps (i : Fin 3) : Finsupp.single i 1 + Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single i 1 + Finsupp.single 0 (1 : ℕ) := by
  intro h
  have e := congrArg (fun f : Fin 3 →₀ ℕ => f 1) (add_left_cancel h)
  simp at e
private lemma expandF (N : ℕ) (i : Fin 3) : F N i = monomial (Finsupp.single i 1 + Finsupp.single 1 1) (N : ℤ) - monomial (Finsupp.single i 1 + Finsupp.single 0 1) (N : ℤ) := by
  simp only [F, mul_sub, X, C_mul_monomial, monomial_mul, mul_one, one_mul]
private lemma ht (N : ℕ) (h : 0 < N) (i : Fin 3) : height (F N i) = N := by
  classical
  unfold height
  rw [expandF]
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    simp only [coeff_sub, coeff_monomial]
    split_ifs <;> simp_all
  · apply Finset.le_sup_of_le (b := Finsupp.single i 1 + Finsupp.single 1 1)
    · simp [mem_support_iff, coeff_sub, coeff_monomial, Ne.symm (exps i), Nat.ne_of_gt h]
    · simp [coeff_sub, coeff_monomial, Ne.symm (exps i)]
theorem OMA.solution : type_of% @OMA.S_mo_311947.main := by
  intro N h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (isHomogeneous_X _ _).mul ((isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)))
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hz : C (N : ℤ) * (X (1 : Fin 3) - X 0 : MvPolynomial (Fin 3) ℤ) ≠ 0 := mul_ne_zero (by simp [Nat.ne_of_gt h]) (sub_ne_zero.mpr (by simp))
    simp only [F, ← smul_mul_assoc, ← Finset.sum_mul] at hg
    exact Fintype.linearIndependent_iff.mp (linearIndependent_X (Fin 3) ℤ) g ((mul_eq_zero.mp hg).resolve_right hz) i
  · simpa only [ht N h] using (Finset.sup_const (Finset.univ_nonempty (α := Fin 3)) N)
  · intro a b hab
    have := congrFun hab 2
    simpa [point] using this
  · intro k hk
    refine ⟨by simp [point], ?_, ?_⟩
    · intro i
      change _ ≠ 0 ∧ _ < 6*N
      by_cases hi : i = 2
      · simp only [point, if_pos hi, ← Nat.cast_succ, Int.natAbs_natCast]; constructor <;> omega
      · simp [point, hi]; omega
    · intro i
      simp [F, point]
