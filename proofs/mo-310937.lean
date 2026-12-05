import OMAStatements.S_mo_310937
import Mathlib

open scoped BigOperators
open OMA.S_mo_310937

private lemma vars_mem (i : Fin 2) : MvPolynomial.X i ∈ monomialIdeal := by
  classical
  apply Ideal.subset_span
  refine ⟨Finsupp.single i 1, ?_, rfl⟩
  intro x hx
  have h : ∀ j : Fin 2, (Finsupp.single i (1 : ℕ)) j = if j = i then 1 else 0 := by
    intro j
    by_cases e : j = i <;> simp [e]
  simp only [h, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hx.2 i

private lemma sub_const_mem (p : MvPolynomial (Fin 2) ℂ) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ monomialIdeal := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact monomialIdeal.add_mem hp hq
  | mul_X p i hp =>
    simpa using monomialIdeal.mul_mem_left p (vars_mem i)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310937.main) := by
  rintro ⟨e⟩
  have hsurj : Function.Surjective
      (algebraMap ℂ (MvPolynomial (Fin 2) ℂ ⧸ (linearIdeal ⊔ monomialIdeal))) := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨MvPolynomial.constantCoeff p, ?_⟩
    change Ideal.Quotient.mk _ (MvPolynomial.C (MvPolynomial.constantCoeff p)) = _
    symm
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact (show monomialIdeal ≤ linearIdeal ⊔ monomialIdeal from le_sup_right) (sub_const_mem p)
  obtain ⟨c, hc⟩ := hsurj (e.symm DualNumber.eps)
  have h := congrArg e hc
  rw [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at h
  have h' := congrArg (TrivSqZeroExt.snd : DualNumber ℂ → ℂ) h
  change (0 : ℂ) = 1 at h'
  exact zero_ne_one h'
