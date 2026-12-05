import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

/-!
Let s be the product of the odd primes occurring exactly once in n.
For a repeated odd prime q, the prime factors of gcd(s, 1 + q ^ e)
are exactly the primes counted by the target with witness q.
These gcds for distinct q are pairwise coprime: a common prime would
occur twice on the product side of the unitary balance equation and
only once in 2 * n. Thus counting the nonunit gcds and bounding the
number of prime factors of a single gcd are separate necessary bounds.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      1 < Nat.gcd s (1 + q ^ n.factorization q))).card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      (Nat.gcd s (1 + q ^ n.factorization q)).primeFactors.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn _ => ?_⟩
  let simple := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let s := ∏ p ∈ simple, p
  let g := fun q => Nat.gcd s (1 + q ^ n.factorization q)
  let sources := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ 1 < g q)
  apply le_trans (b := (sources.biUnion (fun q => (g q).primeFactors)).card)
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hpn, hp2, hp1, q, hqn, hq2, hqe, _, hd⟩ := Finset.mem_filter.mp hp
    have hps : p ∈ simple := Finset.mem_filter.mpr ⟨hpn, hp2, hp1⟩
    have hpg : p ∣ g q := Nat.dvd_gcd (Finset.dvd_prod_of_mem (fun r => r) hps) hd
    have hg : 0 < g q := Nat.gcd_pos_of_pos_right _ (by omega)
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hlarge : 1 < g q := hprime.one_lt.trans_le (Nat.le_of_dvd hg hpg)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqn, hq2, hqe, hlarge⟩,
      Nat.mem_primeFactors.mpr ⟨hprime, hpg, hg.ne'⟩⟩
  · apply (Finset.card_biUnion_le_card_mul _ _ B ?_).trans
    · exact Nat.mul_le_mul_right B (hA n hn)
    · intro q hq
      obtain ⟨hqn, hq2, hqe, _⟩ := Finset.mem_filter.mp hq
      exact hB n hn q hqn hq2 hqe

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1
