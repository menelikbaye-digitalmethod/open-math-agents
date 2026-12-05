import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2

-- A Mersenne prime in residue class one has odd order for the base two.
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 3 = 1 → p + 1 = 2 ^ (p + 1).log2 →
    ¬ p ∣ 2 ^ a + 1

-- Count only primes supplied by a shift of a larger simple prime.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2 ∧
        ∃ q ∈ S, p < q ∧ p ∣ q + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1.H1 := by
  intro exclude linked c hc powerful U hthree hmass
  obtain ⟨K, hK⟩ := linked c hc powerful hthree hmass
  refine ⟨U.primeFactors.card + K, ?_⟩
  intro a S ha hcard hp E
  let T := S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2 ∧
    ∃ q ∈ S, p < q ∧ p ∣ q + 1)
  have hT : T.card ≤ K := hK a S ha hcard hp E
  have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  apply (Finset.card_le_card (t := U.primeFactors ∪ T) ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hT _))
  intro p h
  obtain ⟨hs, hmod, hpow⟩ := Finset.mem_filter.mp h
  have prime := (hp p hs).1
  have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hs)
    (2 * (2 ^ a * c))
  rw [← E] at hd
  rcases prime.dvd_mul.mp hd with core | shifts
  · rcases prime.dvd_mul.mp core with impossible | fixed
    · exact False.elim (exclude p a prime hmod hpow impossible)
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨prime, fixed, hU⟩)
  · obtain ⟨q, hq, hdq⟩ := (prime.prime.dvd_finsetProd_iff _).mp shifts
    have d : p ∣ q + 1 := by simpa [Nat.add_comm] using hdq
    have le := Nat.le_of_dvd (by omega : 0 < q + 1) d
    have pne : p ≠ q + 1 := by
      intro eq
      have po := prime.odd_of_ne_two (by omega)
      have qo := (hp q hq).1.odd_of_ne_two (by
        rintro rfl
        exact (hp 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c))
      obtain ⟨i, hi⟩ := po
      obtain ⟨j, hj⟩ := qo
      omega
    have neq : p ≠ q := by
      rintro rfl
      have : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr d
      have := Nat.le_of_dvd (by decide : 0 < 1) this
      have := prime.two_le
      omega
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hs, hmod, hpow, q, hq, by omega, d⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2
