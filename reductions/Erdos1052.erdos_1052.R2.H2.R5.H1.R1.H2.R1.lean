import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R1

/-- Along some edge from p to an odd factor q of its successor, the
odd part of the next successor is bounded in terms of the core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      ∀ p ∈ S, let T := (1 + p).primeFactors.erase 2
               T.Nonempty → (∀ r ∈ T, r % 3 = 1) →
               ∃ q ∈ T, ∃ k d : ℕ, Odd d ∧ q + 1 = 2 ^ k * d ∧ d ≤ A

/-- For each fixed odd cofactor d, bound the dyadic exponent of the
successor of a prime in S that itself divides another successor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ d : ℕ, Odd d → ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      ∀ q ∈ S, q % 3 = 1 → (∃ p ∈ S, q ∣ 1 + p) →
        ∀ k : ℕ, q + 1 = 2 ^ k * d → k ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1.H2 := by
  classical
  intro cofactor exponent c hc powerful
  obtain ⟨B, pick⟩ := cofactor c hc powerful
  let K (d : ℕ) := if h : Odd d then (exponent c hc powerful d h).choose else 0
  let L := (Finset.range (B + 1)).sup K
  refine ⟨max c (2 ^ L * B), ?_⟩
  intro a S b u ha size interval primes balance odd layers p hp T nonempty residue
  obtain ⟨q, hq, k, d, hd, eqn, small⟩ :=
    pick a S ha size interval primes balance odd layers p hp nonempty residue
  obtain ⟨ne, fac⟩ := Finset.mem_erase.mp hq
  have prime := Nat.prime_of_mem_primeFactors fac
  have divides := Nat.dvd_of_mem_primeFactors fac
  refine ⟨q, hq, ?_⟩
  by_cases core : q ∣ c
  · exact (Nat.le_of_dvd hc.pos core).trans (Nat.le_max_left ..)
  have away : ¬ q ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have rhs : q ∣ (2 * b) * ∏ r ∈ S, r := by
    rw [← balance]
    exact dvd_mul_of_dvd_right (divides.trans (Finset.dvd_prod_of_mem (fun r => 1 + r) hp)) _
  have member : q ∈ S := by
    rcases prime.dvd_mul.mp rhs with h | h
    · rcases prime.dvd_mul.mp h with h | h
      · exact (away h).elim
      rcases prime.dvd_mul.mp h with h | h
      · exact (away (prime.dvd_of_dvd_pow h)).elim
      · exact (core h).elim
    · obtain ⟨r, hr, div⟩ := (prime.prime.dvd_finsetProd_iff id).mp h
      exact (Nat.prime_dvd_prime_iff_eq prime (primes r hr).1).mp div ▸ hr
  have bound := (exponent c hc powerful d hd).choose_spec a S ha size interval
    primes balance odd layers q member (residue q hq) ⟨p, hp, divides⟩ k eqn
  have leK : k ≤ K d := by simpa [K, hd] using bound
  have leL : K d ≤ L := Finset.le_sup (f := K) (Finset.mem_range.mpr (by omega))
  have prod := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (leK.trans leL)) small
  exact (show q ≤ 2 ^ L * B by omega).trans (Nat.le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R1
