import OMAStatements.S_mo_286473
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_286473.main := by
  intro n hn k hk
  classical
  set f : MvPolynomial (Fin n) ℝ := psum (Fin n) ℝ k with hf
  have hd : ∀ j : Fin n, pderiv j f = monomial (Finsupp.single j (k - 1)) (k : ℝ) := by
    intro j
    rw [hf, psum, map_sum, Finset.sum_eq_single j]
    · rw [X_pow_eq_monomial, pderiv_monomial_single, one_mul]
    · intro i _ hij
      rw [X_pow_eq_monomial, pderiv_monomial]
      simp [Ne.symm hij]
    · simp
  have hE : OMA.S_mo_286473.E f = ∑ j, ((k : ℝ) - 1) • pderiv j f := by
    unfold OMA.S_mo_286473.E
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hd, pderiv_monomial_single, X, monomial_mul, smul_monomial]
    rw [← Finsupp.single_add, show 1 + (k - 1 - 1) = k - 1 by omega]
    congr 1
    rw [smul_eq_mul]
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  have hspan : Submodule.span ℝ (OMA.S_mo_286473.A f) = Submodule.span ℝ (Set.range (fun i => pderiv i f)) := by
    unfold OMA.S_mo_286473.A
    rw [Submodule.span_union]
    apply sup_eq_left.mpr
    rw [Submodule.span_le, Set.singleton_subset_iff, hE]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hli : LinearIndependent ℝ (fun i => pderiv i f) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (coeff (Finsupp.single i (k - 1))) hg
    simp only [hd, coeff_sum, coeff_smul, coeff_monomial] at this
    rw [Finset.sum_eq_single i] at this
    · simp at this
      rcases this with h | h
      · exact h
      · exfalso; have : (k : ℝ) ≠ 0 := by positivity
        exact this (by exact_mod_cast h)
    · intro b _ hb
      rw [if_neg]; · simp
      intro h
      exact hb ((Finsupp.single_left_inj (by omega)).mp h)
    · simp
  refine ⟨?_, psum_isSymmetric _ _ _, ?_⟩
  · rw [hf, psum]
    exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i k)
  · rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
