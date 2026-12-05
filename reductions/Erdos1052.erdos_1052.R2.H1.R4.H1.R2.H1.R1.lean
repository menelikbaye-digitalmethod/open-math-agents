import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2

/-! Valuation conservation splits primes surviving cube removal into global residues and shared divisors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2

/-- Bound the primes in the cube-free part of the total divisor sum
at which minus one is a quadratic residue. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ r : ℕ, r.Prime → (∃ x : ℕ, r ∣ 1 + x ^ 2) →
      ¬ 3 ∣ (2 * n).factorization r → r ≤ A

/-- Bound common primes of two distinct shifted prime powers when both
valuations survive cube removal and cancel in the total modulo three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, p ≠ q → ∀ r : ℕ, r.Prime →
    3 ∣ (2 * n).factorization r →
    ¬ 3 ∣ (1 + q ^ n.factorization q).factorization r →
    ¬ 3 ∣ (1 + p ^ n.factorization p).factorization r → r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs q hq ho _ he
  dsimp only
  intro r hr hv
  have hprime := Nat.prime_of_mem_primeFactors hr
  by_cases ht : 3 ∣ (2 * n).factorization r
  · apply le_max_of_le_right
    let v := fun p : ℕ => (1 + p ^ n.factorization p).factorization r
    obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hnpos.ne'] at hsum
    have htotal : 3 ∣ ∑ p ∈ n.primeFactors, v p := by
      rw [← hsum, Nat.factorization_prod (fun p _ => by positivity),
        Finsupp.finsetSum_apply] at ht
      exact ht
    by_contra! hlarge
    have hrest : 3 ∣ ∑ p ∈ n.primeFactors.erase q, v p := by
      apply Finset.dvd_sum
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      by_contra hbad
      exact (Nat.not_le_of_lt hlarge) (hB n hn hs q hq ho he p hmem hne r hprime ht hv hbad)
    rw [← Finset.sum_erase_add _ _ hq] at htotal
    exact hv ((Nat.dvd_add_iff_right hrest).mpr htotal)
  · apply le_max_of_le_left
    apply hA n hn hs r hprime _ ht
    obtain ⟨k, hk⟩ := he
    refine ⟨q ^ k, ?_⟩
    simpa [hk, pow_add, pow_two] using Nat.dvd_of_mem_primeFactors hr

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H1_R1
