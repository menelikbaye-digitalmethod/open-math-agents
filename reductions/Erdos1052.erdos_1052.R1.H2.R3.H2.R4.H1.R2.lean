import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2

/-- Distinct prime divisors above the kth root have product dividing m,
so there can be at most k of them. -/
def H1 : Prop :=
  ∀ m k : ℕ, 0 < m → ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ p ∣ m ∧ m < p ^ k) → s.card ≤ k

/-- For some fixed root threshold, only boundedly many small odd support
primes divide any one unitary factor. -/
def H2 : Prop :=
  ∃ k b : ℕ, 2 ≤ k ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    ∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p =>
        p ∣ 1 + r ^ n.factorization r ∧ p ^ k ≤ 1 + r ^ n.factorization r).card ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4.H1 := by
  intro hlarge ⟨k, b, _, hsmall⟩
  refine ⟨b + k, ?_⟩
  intro n hn hrep r hr
  let m := 1 + r ^ n.factorization r
  let s := (n.primeFactors.erase 2).filter fun p => p ∣ m
  let t := (n.primeFactors.erase 2).filter fun p => p ∣ m ∧ p ^ k ≤ m
  have ht : t ⊆ s := by
    intro p hp
    obtain ⟨hm, hd, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm, hd⟩
  have hbig : (s \ t).card ≤ k := by
    apply hlarge m k (by dsimp [m]; omega)
    intro p hp
    obtain ⟨hs, hnt⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hs
    refine ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm), hd, ?_⟩
    exact lt_of_not_ge fun h => hnt (Finset.mem_filter.mpr ⟨hm, hd, h⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card ht
  have hbound : t.card ≤ b := hsmall n hn hrep r hr
  change s.card ≤ b + k
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2
