import OMAStatements.S_mo_480646

/-!
# Map between Weyl modules in terms of Young tableaux (MathOverflow #480646)

Proves `OMA.S_mo_480646.main`: for every `n ≥ 2` and `k ≥ 1`, `tableauMap` is not injective.

On any polynomial `P`, `rawTableauMap hn P = X 0 ^ 2 * ∑ i : Fin n, pderiv i P`.
Taking `P := (X 0 - X 1) ^ k` gives a nonzero degree-`k` homogeneous polynomial with
`∑ i, pderiv i P = 0`, hence `tableauMap P = 0`.
-/

open OMA.S_mo_480646 MvPolynomial

private lemma rawTableauMap_eq {n : ℕ} (hn : 0 < n) (P : MvPolynomial (Fin n) ℂ) :
    rawTableauMap hn P = X ⟨0, hn⟩ ^ 2 * ∑ i : Fin n, pderiv i P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, mul_add, hp, hq]
  | monomial T c =>
    by_cases hc : c = 0
    · simp [hc]
    · have hraw : rawTableauMap hn (monomial T c) = c • tableauStep hn T := by
        change ∑ S ∈ (monomial T c).support, (monomial T c).coeff S • tableauStep hn S = _
        rw [support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]
      rw [hraw, tableauStep]
      simp only [Finset.mul_sum, Finset.smul_sum, smul_eq_C_mul, pderiv_monomial]
      congr 1
      refine funext fun i => ?_
      by_cases hi : T i = 0
      · simp [hi]
      · simp only [X, C_apply, sq]
        rw [monomial_mul, monomial_mul, monomial_mul, monomial_mul, monomial_mul]
        simp only [one_mul, mul_one, zero_add]
        congr 1
        ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_480646.main := by
  intro n k hn hk hinj
  have h0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, h0⟩
  let i1 : Fin n := ⟨1, hn⟩
  let Q : MvPolynomial (Fin n) ℂ := X i0 - X i1
  let P : MvPolynomial (Fin n) ℂ := Q ^ k
  have hQhom : Q.IsHomogeneous 1 := (isHomogeneous_X ℂ i0).sub (isHomogeneous_X ℂ i1)
  have hPhom : P ∈ homogeneousSubmodule (Fin n) ℂ k := by
    rw [mem_homogeneousSubmodule]
    simpa [P] using hQhom.pow k
  have hPne : (⟨P, hPhom⟩ : homogeneousSubmodule (Fin n) ℂ k) ≠ 0 := by
    intro h0eq
    have hP0 : P = 0 := congrArg Subtype.val h0eq
    have hev := congrArg (eval (fun i : Fin n => if i.val = 0 then (1 : ℂ) else 0)) hP0
    simp [P, Q, i0, i1] at hev
  have hpderiv : ∑ i : Fin n, pderiv i P = 0 := by
    simp only [P, pderiv_pow, ← Finset.mul_sum]
    have hsumQ : ∑ i : Fin n, pderiv i Q = 0 := by
      have hterm : ∀ i : Fin n, pderiv i Q =
          (if i = i0 then (1 : MvPolynomial (Fin n) ℂ) else 0) -
          (if i = i1 then 1 else 0) := by
        intro i
        simp [Q, pderiv_X, Pi.single_apply, eq_comm]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial,
        sub_self]
    rw [hsumQ, mul_zero]
  have hmap0 : tableauMap n k h0 ⟨P, hPhom⟩ = 0 := by
    apply Subtype.ext
    change rawTableauMap h0 P = 0
    rw [rawTableauMap_eq h0 P, hpderiv, mul_zero]
  have hzero : (⟨P, hPhom⟩ : homogeneousSubmodule (Fin n) ℂ k) = 0 :=
    hinj (hmap0.trans (map_zero _).symm)
  exact hPne hzero
