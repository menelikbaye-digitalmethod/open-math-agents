import OMAStatements.S_arxiv_1802_04685
import Mathlib

-- Theorem 3.4 of arXiv:1802.04685. With g = (x, y) -> (A, B) and w = g u, the chain rule gives
-- Jac(A, g u) = g(u_y) * Jac(A, B), so u_y = 0 because Jac(A, B) is a nonzero constant and g is
-- injective. In characteristic zero u_y = 0 forces u to be a polynomial in x, hence w = g u is a
-- polynomial in A.

namespace OMA.Proof_arxiv_1802_04685

open MvPolynomial

/-- Chain rule for the substitution `(x, y) -> (f 0, f 1)`. -/
theorem chain {D : Type*} [CommRing D] (f : Fin 2 → MvPolynomial (Fin 2) D) (i : Fin 2)
    (u : MvPolynomial (Fin 2) D) :
    pderiv i (aeval f u) =
      aeval f (pderiv 0 u) * pderiv i (f 0) + aeval f (pderiv 1 u) * pderiv i (f 1) := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add]
    fin_cases n <;> simp <;> ring

/-- The Euler-type operator `y * d/dy` multiplies each monomial by its degree in `y`. -/
theorem coeff_euler {D : Type*} [CommRing D] (u : MvPolynomial (Fin 2) D) (m : Fin 2 →₀ ℕ) :
    coeff m (X 1 * pderiv 1 u) = (m 1 : D) * coeff m u := by
  induction u using MvPolynomial.induction_on' with
  | monomial a b =>
    rw [pderiv_monomial]
    by_cases h : a 1 = 0
    · simp only [h, Nat.cast_zero, mul_zero, monomial_zero, coeff_zero, coeff_monomial]
      split_ifs with h2
      · subst h2; simp [h]
      · simp
    · have : X 1 * monomial (a - Finsupp.single 1 1) (b * (a 1 : D)) =
          monomial a (b * (a 1 : D)) := by
        have e : Finsupp.single 1 1 + (a - Finsupp.single 1 1) = a := by
          ext j
          fin_cases j
          · simp
          · simp only [Fin.mk_one, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply,
              Pi.sub_apply, Finsupp.single_eq_same]
            omega
        rw [X, monomial_mul, e, one_mul]
      rw [this]
      simp only [coeff_monomial]
      split_ifs with h2
      · subst h2; ring
      · simp
  | add p q hp hq => simp only [map_add, mul_add, coeff_add, hp, hq]

/-- In characteristic zero, a polynomial with vanishing `y`-derivative is a polynomial in `x`. -/
theorem in_x {D : Type*} [CommRing D] [IsDomain D] [CharZero D] (u : MvPolynomial (Fin 2) D)
    (hu : pderiv 1 u = 0) : ∃ p : Polynomial D, u = Polynomial.aeval (X 0) p := by
  have key : ∀ m ∈ u.support, m 1 = 0 := by
    intro m hm
    have h := coeff_euler u m
    rw [hu, mul_zero, coeff_zero] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (mem_support_iff.mp hm)
  refine ⟨∑ m ∈ u.support, Polynomial.monomial (m 0) (coeff m u), ?_⟩
  rw [map_sum]
  conv_lhs => rw [u.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, key m hm,
    pow_zero, mul_one, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp [algebraMap_eq]

end OMA.Proof_arxiv_1802_04685

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04685.main := by
  intro D _ _ _ A B w hAB hAw hauto
  obtain ⟨d, hd, hABd⟩ := hAB
  obtain ⟨u, rfl⟩ := hauto.2 w
  have h0 := OMA.Proof_arxiv_1802_04685.chain ![A, B] 0 u
  have h1 := OMA.Proof_arxiv_1802_04685.chain ![A, B] 1 u
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hprod : aeval ![A, B] (pderiv 1 u) * C d = 0 := by
    rw [← hABd, ← hAw]
    unfold OMA.S_arxiv_1802_04685.jac
    rw [h0, h1]
    ring
  have hd0 : (C d : MvPolynomial (Fin 2) D) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact hd.ne_zero
  have hz : aeval ![A, B] (pderiv 1 u) = 0 := (mul_eq_zero.mp hprod).resolve_right hd0
  have hu : pderiv 1 u = 0 := hauto.1 (by rw [hz, map_zero])
  obtain ⟨p, rfl⟩ := OMA.Proof_arxiv_1802_04685.in_x u hu
  refine ⟨p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply]
  simp
