import OMAReductions.R_oeis_a054979_R1

-- Reduction oeis-a054979.R1.H2.R1 of step oeis-a054979.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- Step H2 says every e-perfect number is divisible by 9. The 3-adic part reduces to divisibility by 3:
-- if 3 divides an e-perfect k exactly once, the exponential-divisor sum factors as
-- sigmaE (3 * m) = 3 * sigmaE m, so m = k / 3 is e-perfect and not divisible by 3. Hence H2 follows from
--   H1: every even e-perfect number is divisible by 3 (the open core), and
--   H2: every e-perfect number is even, i.e. there is no odd e-perfect number
--       (a theorem of E. G. Straus and M. V. Subbarao, On exponential divisors, Duke Math. J. 41 (1974)).
-- Both checked numerically for all 26083 e-perfect numbers up to 3 * 10^6.

namespace OMA.R_oeis_a054979_R1_H2_R1

open OMA.S_oeis_a054979

/-- Every even e-perfect number is divisible by 3. -/
def H1 : Prop := ∀ k : ℕ, IsEPerfect k → Even k → 3 ∣ k

/-- There is no odd e-perfect number (Straus and Subbarao, 1974). -/
def H2 : Prop := ∀ k : ℕ, IsEPerfect k → Even k

lemma sigmaE_three_mul {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m) :
    sigmaE (3 * m) = 3 * sigmaE m := by
  have h3p : Nat.Prime 3 := Nat.prime_three
  have hm0 : m ≠ 0 := hm.ne'
  have hpf : (3 * m).primeFactors = insert 3 m.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) hm0, h3p.primeFactors, Finset.insert_eq]
  have hnot : 3 ∉ m.primeFactors := fun h => h3 (Nat.dvd_of_mem_primeFactors h)
  have hfac : ∀ p, (3 * m).factorization p = (if 3 = p then 1 else 0) + m.factorization p := by
    intro p
    rw [Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply, h3p.factorization,
      Finsupp.single_apply]
  have hf3 : (3 * m).factorization 3 = 1 := by
    rw [hfac, Nat.factorization_eq_zero_of_not_dvd h3]
    simp
  unfold sigmaE
  rw [hpf, Finset.prod_insert hnot, hf3, Nat.divisors_one, Finset.sum_singleton, pow_one]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : p ≠ 3 := fun h => hnot (h ▸ hp)
  rw [hfac, if_neg (fun h => hp3 h.symm), zero_add]

theorem main : H1 → H2 → OMA.R_oeis_a054979_R1.H2 := by
  intro h1 h2 k hk
  have hev : Even k := h2 k hk
  obtain ⟨m, rfl⟩ := h1 k hk hev
  by_cases hm3 : 3 ∣ m
  · obtain ⟨j, rfl⟩ := hm3
    exact ⟨j, by ring⟩
  · exfalso
    have hm : 0 < m := by
      have := hk.1
      omega
    have hs : sigmaE m = 2 * m := by
      have h := hk.2
      rw [sigmaE_three_mul hm hm3] at h
      omega
    have hme : Even m := by
      rcases Nat.even_mul.mp hev with h | h
      · exact absurd h (by decide)
      · exact h
    exact hm3 (h1 m ⟨hm, hs⟩ hme)

end OMA.R_oeis_a054979_R1_H2_R1
