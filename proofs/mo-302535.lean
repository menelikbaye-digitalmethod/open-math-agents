import OMAStatements.S_mo_302535

/-!
For each permutation p, the coefficient of x^target in x^staircase(p) * schur^(2n) equals
count n p: expand schur^(2n) = (∑ over tableaux t of x^weight(t))^(2n) by the multinomial
formula over piAntidiag, merge each product of monomials into the single monomial
x^(staircase(p) + ∑ k t • weight t) with coefficient multinomial(k), and read off the
coefficient of x^target term by term. Summing with the signs gives the identity.
-/

namespace OMA.MO302535

open Finset MvPolynomial OMA.S_mo_302535

/-- The product of the powers of the tableau monomials is one monomial. -/
theorem prod_pow_monomial (k : Tableau → ℕ) :
    ∏ t : Tableau, (monomial (weight t) (1 : ℕ) : MvPolynomial (Fin 4) ℕ) ^ k t
      = monomial (∑ t, k t • weight t) 1 := by
  rw [monomial_sum_one]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [monomial_pow, one_pow]

/-- The coefficient for one permutation is the multinomial count. -/
theorem coeff_eq_count (n : ℕ) (p : Equiv.Perm (Fin 4)) :
    coeff (target n) (monomial (staircase p) 1 * schur ^ (2 * n)) = count n p := by
  unfold schur count
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [prod_pow_monomial, ← C_eq_coe_nat, Nat.cast_id, C_mul_monomial, monomial_mul,
    coeff_monomial, mul_one, one_mul]

end OMA.MO302535

theorem OMA.solution : type_of% @OMA.S_mo_302535.main := by
  intro n
  unfold OMA.S_mo_302535.degree
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [OMA.MO302535.coeff_eq_count]
