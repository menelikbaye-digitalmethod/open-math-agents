import OMAStatements.S_mo_123122

namespace OMA.P_mo_123122

open Polynomial

private lemma comp_X_sq_coeff_even (p : ℚ[X]) (k : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq]
  | monomial n c =>
    simp only [monomial_comp, C_mul_X_pow_eq_monomial, ← pow_mul, coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · have h2 : 2 * n ≠ 2 * k := by omega
      simp [h, h2]

private lemma comp_X_sq_coeff_odd (p : ℚ[X]) (k : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq]
  | monomial n c =>
    simp only [monomial_comp, C_mul_X_pow_eq_monomial, ← pow_mul, coeff_monomial]
    have h2 : 2 * n ≠ 2 * k + 1 := by omega
    simp [h2]

private lemma comp_X_sq_comp_neg_X (p : ℚ[X]) :
    (p.comp (X ^ 2)).comp (-X) = p.comp (X ^ 2) := by
  rw [comp_assoc]
  have h : (X ^ 2 : ℚ[X]).comp (-X) = X ^ 2 := by simp [pow_comp]
  rw [h]

private lemma comp_X_sq_injective {p q : ℚ[X]} (h : p.comp (X ^ 2) = q.comp (X ^ 2)) : p = q := by
  ext k
  have hk := congrArg (fun r : ℚ[X] => r.coeff (2 * k)) h
  simpa [comp_X_sq_coeff_even] using hk

private lemma even_odd_decomp (g : ℚ[X]) :
    ∃ a b : ℚ[X], g = a.comp (X ^ 2) + X * b.comp (X ^ 2) := by
  refine ⟨∑ k ∈ Finset.range (g.natDegree + 1), C (g.coeff (2 * k)) * X ^ k,
          ∑ k ∈ Finset.range (g.natDegree + 1), C (g.coeff (2 * k + 1)) * X ^ k, ?_⟩
  ext m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [coeff_add, comp_X_sq_coeff_even]
    cases k with
    | zero =>
      simp
    | succ k' =>
      rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, coeff_X_mul,
        comp_X_sq_coeff_odd, add_zero]
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hk
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [coeff_add, coeff_X_mul, comp_X_sq_coeff_odd, zero_add, comp_X_sq_coeff_even]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

end OMA.P_mo_123122

open Polynomial OMA.P_mo_123122 in
theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  constructor
  · rintro ⟨g, hfg⟩
    obtain ⟨a, b, rfl⟩ := even_odd_decomp g
    refine ⟨a, b, comp_X_sq_injective ?_⟩
    rw [hfg, add_comp, mul_comp, X_comp, comp_X_sq_comp_neg_X, comp_X_sq_comp_neg_X,
      sub_comp, pow_comp, mul_comp, X_comp, pow_comp]
    ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨a.comp (X ^ 2) + X * b.comp (X ^ 2), ?_⟩
    rw [add_comp, mul_comp, X_comp, comp_X_sq_comp_neg_X, comp_X_sq_comp_neg_X,
      sub_comp, pow_comp, mul_comp, X_comp, pow_comp]
    ring
