import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2
-- Credit: @ChristFollower873461

/-! Prime powers in the kernel/quotient gcd have two different sources.
For Fermat primes, lifting the exponent gives the exact valuation of the odd index.
For all other primes the quotient retains the full seed valuation. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

/-- Shared Fermat prime powers are controlled entirely by the odd exponent index. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let F := 2^(2^a.factorization 2)+1
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
      (∏ p ∈ c.primeFactors.filter (fun p => p ∣ F),
        p ^ min (c.factorization p) ((ordCompl[2] a).factorization p)) ≤ B

/-- Away from Fermat primes only fresh prime powers common to the kernel and seed matter. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let F := 2^(2^a.factorization 2)+1
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
      (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ F),
        p ^ min (c.factorization p) ((2^a+1).factorization p)) ≤ B

/-- Arithmetic reconstruction of the gcd from the two blocks of valuations. -/
def H3 : Prop := ∀ a c : ℕ, 0 < a → 0 < c →
  let F := 2^(2^a.factorization 2)+1
  Nat.gcd c ((2^a+1) / F) =
    (∏ p ∈ c.primeFactors.filter (fun p => p ∣ F),
        p ^ min (c.factorization p) ((ordCompl[2] a).factorization p)) *
    (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ F),
        p ^ min (c.factorization p) ((2^a+1).factorization p))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H2 := by
  rintro ⟨B,hB⟩ ⟨D,hD⟩ reconstruct
  refine ⟨B*D, ?_⟩
  intro n hn S R c a hS hR ha hm
  have hc : 0 < c := Finset.prod_pos fun p hp => pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  rw [reconstruct a c (by omega) hc]
  exact Nat.mul_le_mul (hB n hn hS hR ha hm) (hD n hn hS hR ha hm)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1
