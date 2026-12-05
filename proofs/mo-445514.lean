import OMAStatements.S_mo_445514
open OMA.S_mo_445514 MvPolynomial Finset
private theorem image_monomial (m : ℕ →₀ ℕ) (c : ℚ) :
    scale (monomial m c) = monomial m (c * factor m) := by
  classical
  unfold scale factor
  rw [eval₂Hom_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  rw [← mul_assoc, ← map_mul]
  exact (monomial_eq ..).symm

theorem OMA.solution : type_of% @OMA.S_mo_445514.main := by
  classical
  refine ⟨?_,fun sizes => ?_⟩
  · intro n p m
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [image_monomial,C_mul_monomial,coeff_monomial,coeff_monomial]
      split_ifs with h
      · subst d
        ring
      · ring
    | add f g hf hg =>
      unfold scale at *
      rw [map_add, mul_add, coeff_add, hf, hg]
      simp only [coeff_add, mul_add]
  · intros
    exact Nat.multinomial_spec _ _
