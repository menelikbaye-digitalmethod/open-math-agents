import OMAStatements.S_oeis_a386257
import Mathlib

namespace OMA.Aux_oeis_a386257

open Polynomial

theorem irr0 : Irreducible (C 2 * X + C 1 : ℤ[X]) :=
  irreducible_C_mul_X_add_C (by norm_num) isRelPrime_one_right

theorem irr1 : Irreducible (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]) := by
  have hdeg : (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).degree = 2 :=
    degree_quadratic (by norm_num)
  have hlc : (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).leadingCoeff = 21 :=
    leadingCoeff_quadratic (by norm_num)
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
  · exact (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  · rw [hlc, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hdeg] at hn
    have hn2 : n < 2 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [coeff_X]
  · rw [hdeg]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [coeff_X]
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h2 : r ∣ 21 := by
      have := hr 2
      simpa [coeff_X, coeff_C] using this
    have h0 : r ∣ 22 := by
      have := hr 0
      simpa [coeff_X, coeff_C] using this
    have h1 : r ∣ 22 - 21 := dvd_sub h0 h2
    norm_num at h1
    exact isUnit_of_dvd_one h1

theorem part1 (h : OMA.S_oeis_a386257.GenBunyakovsky) :
    Set.Infinite {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧
      4 * (pq.2 : ℤ) = 21 * (pq.1 : ℤ) ^ 2 - 10 * pq.1 - 99} := by
  have key := h 2 ![C 2 * X + C 1, C 21 * X ^ 2 + C 16 * X + C (-22)] ?_ ?_
  · refine Set.Infinite.mono ?_ (key.image
      (f := fun m : ℕ => (2 * m + 1, (21 * (m : ℤ) ^ 2 + 16 * m - 22).natAbs)) ?_)
    · rintro _ ⟨m, hm, rfl⟩
      have h0 : 0 < (C 2 * X + C 1 : ℤ[X]).eval (m : ℤ) ∧
          ((C 2 * X + C 1 : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 0
      have h1 : 0 < (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).eval (m : ℤ) ∧
          ((C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 1
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at h0 h1
      have e0 : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
      have e1 : 21 * (m : ℤ) ^ 2 + 16 * m + -22 = 21 * (m : ℤ) ^ 2 + 16 * m - 22 := by ring
      rw [e0] at h0
      rw [e1] at h1
      refine ⟨h0.2, h1.2, ?_⟩
      show 4 * (((21 * (m : ℤ) ^ 2 + 16 * m - 22).natAbs : ℕ) : ℤ)
        = 21 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 10 * ((2 * m + 1 : ℕ) : ℤ) - 99
      rw [Int.natAbs_of_nonneg h1.1.le]
      push_cast
      ring
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      omega
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · show Irreducible (C 2 * X + C 1 : ℤ[X]) ∧ 0 < (C 2 * X + C 1 : ℤ[X]).leadingCoeff
      refine ⟨irr0, ?_⟩
      rw [leadingCoeff_linear (by norm_num)]
      norm_num
    · show Irreducible (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]) ∧
        0 < (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).leadingCoeff
      refine ⟨irr1, ?_⟩
      rw [leadingCoeff_quadratic (by norm_num)]
      norm_num
  · intro p hp
    have hprod : ∀ m : ℤ, (∏ i, (![C 2 * X + C 1, C 21 * X ^ 2 + C 16 * X + C (-22)] i :
        ℤ[X]).eval m) = (2 * m + 1) * (21 * m ^ 2 + 16 * m + -22) := by
      intro m
      rw [Fin.prod_univ_two]
      show (C 2 * X + C 1 : ℤ[X]).eval m * (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).eval m = _
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    by_cases hd : (p : ℤ) ∣ 22
    · refine ⟨1, fun hdvd => ?_⟩
      rw [hprod] at hdvd
      norm_num at hdvd
      have h3 : (p : ℤ) ∣ 45 - 2 * 22 := dvd_sub hdvd (hd.mul_left 2)
      norm_num at h3
      have h4 : p ∣ 1 := by exact_mod_cast h3
      have := hp.one_lt
      have := Nat.le_of_dvd (by norm_num) h4
      omega
    · refine ⟨0, fun hdvd => ?_⟩
      rw [hprod] at hdvd
      norm_num at hdvd
      exact hd hdvd

theorem part2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : 4 * (q : ℤ) = 21 * (p : ℤ) ^ 2 - 10 * p - 99) :
    5 * p * q ∈ OMA.S_oeis_a386257.S := by
  have hsum : OMA.S_oeis_a386257.sumSqPrimeFactors (5 * p * q) = 25 + p ^ 2 + q ^ 2 := by
    have h5 : Nat.Prime 5 := by norm_num
    unfold OMA.S_oeis_a386257.sumSqPrimeFactors
    have e : ∑ r ∈ (5 * p * q).primeFactors, (5 * p * q).factorization r * r ^ 2
        = (5 * p * q).factorization.sum (fun r e => e * r ^ 2) := by
      rw [Finsupp.sum, Nat.support_factorization]
    have hz : ∀ a : ℕ, (fun r e : ℕ => e * r ^ 2) a 0 = 0 := by
      intro a
      simp
    have ha : ∀ a b c : ℕ, (fun r e : ℕ => e * r ^ 2) a (b + c)
        = (fun r e : ℕ => e * r ^ 2) a b + (fun r e : ℕ => e * r ^ 2) a c := by
      intro a b c
      simp [add_mul]
    rw [e, Nat.factorization_mul (Nat.mul_ne_zero (by norm_num) hp.ne_zero) hq.ne_zero,
      Nat.factorization_mul (by norm_num) hp.ne_zero, h5.factorization, hp.factorization,
      hq.factorization, Finsupp.sum_add_index' hz ha, Finsupp.sum_add_index' hz ha,
      Finsupp.sum_single_index (hz 5), Finsupp.sum_single_index (hz p),
      Finsupp.sum_single_index (hz q)]
    norm_num
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
    · exfalso
      norm_num at h
      omega
    · exact ⟨m, hm⟩
  have hqz : (q : ℤ) = 21 * (m : ℤ) ^ 2 + 16 * m - 22 := by
    push_cast at h
    linarith
  refine ⟨Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hq.pos, ⟨q + 5 * m + 2, ?_⟩⟩
  rw [hsum]
  zify
  rw [hqz]
  ring

end OMA.Aux_oeis_a386257

theorem OMA.solution : type_of% @OMA.S_oeis_a386257.main :=
  ⟨OMA.Aux_oeis_a386257.part1, OMA.Aux_oeis_a386257.part2⟩
