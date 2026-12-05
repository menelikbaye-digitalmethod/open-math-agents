import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Reduction by prime factorization of partition values
-/

-- Reduction OeisA41.noPowerPartitionNumber.R1.H3.R1 of step OeisA41.noPowerPartitionNumber.R1.H3
-- Credit: @Alewawa

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R1

/-- A partition value that is a positive power of a prime has a 3-smooth exponent. -/
def H1 : Prop :=
  ∀ (k q a : ℕ), q.Prime → 0 < a → Nat.partitionNumber k = q ^ a →
    a.primeFactors ⊆ ({2, 3} : Finset ℕ)

/-- For a partition value with at least two prime factors, an exponent surviving
the least prime factor must fail at a different prime factor. -/
def H2 : Prop :=
  ∀ (k p : ℕ), p.Prime → 5 ≤ p →
    let n := Nat.partitionNumber k
    1 < n.primeFactors.card → p ∣ n.factorization n.minFac →
      ∃ q ∈ n.primeFactors.erase n.minFac, ¬ p ∣ n.factorization q

theorem main : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1.H3 := by
  intro h1 h2 k p hp hp5
  rintro ⟨b, hb, hpow⟩
  have hn : 1 < Nat.partitionNumber k := by
    rw [← hpow]
    exact Nat.one_lt_pow hp.ne_zero hb
  have hdvd (q : ℕ) : p ∣ (Nat.partitionNumber k).factorization q := by
    rw [← hpow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  by_cases hprimePow : IsPrimePow (Nat.partitionNumber k)
  · obtain ⟨q, a, hq, ha, heq⟩ :=
      (isPrimePow_nat_iff (Nat.partitionNumber k)).mp hprimePow
    have hpa : p ∣ a := by
      simpa only [← heq, Nat.factorization_pow_self hq] using hdvd q
    have hsmall := h1 k q a hq ha heq.symm (hp.mem_primeFactors hpa ha.ne')
    simp at hsmall
    omega
  · have hcard : 1 < (Nat.partitionNumber k).primeFactors.card :=
      Finset.one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hprimePow)
    obtain ⟨q, _, hq⟩ := h2 k p hp hp5 hcard (hdvd (Nat.partitionNumber k).minFac)
    exact hq (hdvd q)

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R1
