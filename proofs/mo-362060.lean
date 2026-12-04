import OMAStatements.S_mo_362060
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open Polynomial OMA.S_mo_362060

private theorem critical_deriv (n m : ℕ) (v : Fin m → ℂ) (hmn : m < n) :
    (basePoly n m v).derivative = X ^ (n - m - 1) * criticalPart n m v := by
  obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
  unfold basePoly criticalPart
  rw [derivative_mul, derivative_X_pow, hk, Nat.add_sub_cancel,
    show (X : ℂ[X]) ^ (k + 1) = X ^ k * X from pow_succ _ _]
  ring

private theorem degree_factors (m : ℕ) (v : Fin m → ℂ) : (factors m v).natDegree = m := by
  simpa [factors] using natDegree_finsetProd_X_sub_C_eq_card (Finset.univ : Finset (Fin m)) v

private theorem eval_values_ne (n m : ℕ) (v : Fin m → ℂ) (t : ℂ) :
    (criticalValues n m v).eval t ≠ 0 ↔
      ∀ w ∈ (criticalPart n m v).roots, t ≠ (basePoly n m v).eval w := by
  classical
  simp [criticalValues, eval_multiset_prod, Multiset.map_map,
    Multiset.prod_eq_zero_iff, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  classical
  intro n m v hm hmn
  have hA : factors m v ≠ 0 := by
    intro h
    have := degree_factors m v
    simp [h] at this
    omega
  have hP : (basePoly n m v).natDegree = n := by
    rw [basePoly, natDegree_mul (pow_ne_zero _ X_ne_zero) hA, natDegree_X_pow, degree_factors]
    omega
  have hdeg := natDegree_derivative (basePoly n m v)
  rw [hP, critical_deriv n m v hmn] at hdeg
  have hC : criticalPart n m v ≠ 0 := by
    intro h
    simp [h] at hdeg
    omega
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hC, natDegree_X_pow] at hdeg
  have hcdeg : (criticalPart n m v).natDegree = m := by omega
  refine ⟨monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), ?_, ?_⟩
  · unfold criticalValues
    change ((criticalPart n m v).roots.map ((fun x : ℂ => X - C x) ∘
      (fun w => (basePoly n m v).eval w))).prod.natDegree = m
    rw [← Multiset.map_map, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      IsAlgClosed.card_roots_eq_natDegree, hcdeg]
  · intro z hz
    rw [eval_values_ne]
    have deriv (w : ℂ) : (shiftedPoly n m v z).derivative.eval w =
        w ^ (n - m - 1) * (criticalPart n m v).eval w := by
      simp only [shiftedPoly, derivative_sub, derivative_C, sub_zero, critical_deriv n m v hmn,
        eval_mul, eval_pow, eval_X]
    constructor
    · intro h w hw ht
      have hs : (shiftedPoly n m v z).IsRoot w := by
        simp [Polynomial.IsRoot, shiftedPoly, ht]
      apply h w hs
      have hc := (mem_roots hC).mp hw
      simp [Polynomial.IsRoot, deriv, hc.eq_zero]
    · intro h w hw hd
      have he : (basePoly n m v).eval w = z ^ n := by
        simpa [Polynomial.IsRoot, shiftedPoly, sub_eq_zero] using hw
      have hw0 : w ≠ 0 := by
        intro hw0
        subst w
        simp [basePoly, zero_pow (by omega : n - m ≠ 0)] at he
        exact (pow_ne_zero _ hz) he.symm
      have hc : (criticalPart n m v).IsRoot w := by
        rcases mul_eq_zero.mp ((deriv w).symm.trans hd.eq_zero) with h0 | h0
        · exact ((pow_ne_zero _ hw0) h0).elim
        · exact h0
      exact h w ((mem_roots hC).mpr hc) he.symm
