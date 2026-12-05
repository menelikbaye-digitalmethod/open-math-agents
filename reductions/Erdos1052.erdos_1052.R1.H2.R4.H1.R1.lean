import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

/-! Group simple odd prime factors by the valuation of p + 1. If level k
contains at most C k primes and all levels lie below d, their total weight
is at most the sum of k * C k over k < d.

Credit: @bennybuoy
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1

open scoped BigOperators

/-- For each fixed valuation of p + 1, bound the number of simple odd primes
attaining it. The bound may depend on the valuation. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => (1 + p).factorization 2 = k)).card ≤ C

/-- Some fixed power of two excludes the residue class of minus one
among the simple odd primes of every qualifying number. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → ¬ 2 ^ d ∣ 1 + p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H1 := by
  intro hcount ⟨d, hexclude⟩
  unfold H1 at hcount
  choose C hC using hcount
  refine ⟨∑ k ∈ Finset.range d, C k * k, fun n hn hnsq => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let w := fun p : ℕ => (1 + p).factorization 2
  change (∑ p ∈ S, w p) ≤ _
  have hlevels : ∀ p ∈ S, w p ∈ Finset.range d := by
    intro p hp
    obtain ⟨hprime, hodd, hsimple⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_range.mpr
    apply lt_of_not_ge
    intro hle
    exact hexclude n hn hnsq p hprime hodd hsimple
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1 + p ≠ 0)).mpr hle)
  rw [← Finset.sum_fiberwise_of_maps_to' hlevels (fun k => k)]
  apply Finset.sum_le_sum
  intro k _
  simp only [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right k (hC k n hn hnsq)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1
