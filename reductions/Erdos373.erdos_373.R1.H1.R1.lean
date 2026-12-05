import OMAReductions.R_Erdos373_erdos_373_R1

-- Reduction Erdos373.erdos_373.R1.H1.R1 of step Erdos373.erdos_373.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos373_erdos_373_R1_H1_R1

open Finset

/-- Uniform control of each prime power in the factorization of a consecutive product. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ, 0 < m →
    let n := m * (m + 1)
    let r := ∏ p ∈ n.primeFactors, p
    ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ r ^ A

/-- The product of the prime powers outside a bounded set of primes has polynomial
size in the radical of the consecutive product. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, 0 < m →
    let n := m * (m + 1)
    let r := ∏ p ∈ n.primeFactors, p
    ∃ s : Finset ℕ, s ⊆ n.primeFactors ∧ s.card ≤ B ∧
      (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) ≤ r ^ B

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B + A * B, (Set.finite_singleton (0 : ℕ)).subset ?_⟩
  intro m hm
  by_contra hzero
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by simpa using hzero)
  let n := m * (m + 1)
  let r := ∏ p ∈ n.primeFactors, p
  have hnpos : 0 < n := Nat.mul_pos hmpos (Nat.succ_pos m)
  have hrpos : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  obtain ⟨s, hs, hcard, hrest⟩ := hB m hmpos
  have hsbound : (∏ p ∈ s, p ^ n.factorization p) ≤ (r ^ A) ^ B := by
    calc
      (∏ p ∈ s, p ^ n.factorization p) ≤ ∏ _p ∈ s, r ^ A :=
        Finset.prod_le_prod' fun p hp => hA m hmpos p (hs hp)
      _ = (r ^ A) ^ s.card := Finset.prod_const _
      _ ≤ (r ^ A) ^ B := Nat.pow_le_pow_right (pow_pos hrpos A) hcard
  have hbound : m + 1 ≤ r ^ (B + A * B) := by
    calc
      m + 1 ≤ n := by
        simpa [n] using Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hmpos)
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hnpos.ne'
      _ = (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) *
          (∏ p ∈ s, p ^ n.factorization p) := (Finset.prod_sdiff hs).symm
      _ ≤ r ^ B * (r ^ A) ^ B := Nat.mul_le_mul hrest hsbound
      _ = r ^ (B + A * B) := by rw [pow_add, pow_mul]
  exact (not_lt_of_ge hbound) hm

end OMA.R_Erdos373_erdos_373_R1_H1_R1
