import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2

open Finset

/-- In a uniformly chosen subset, two distinct witnesses land on opposite
sides half the time. Averaging gives a single cut capturing at least half
the primes with two witnesses. -/
def H1 : Prop :=
  ∀ (s t : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ t, p.Prime) →
    ∃ u ⊆ s,
      (t.filter (fun p => 2 ≤ (s.filter (fun q => p ∣ f q)).card)).card ≤
        2 * (t.filter (fun p => p ∣ Nat.gcd (∏ q ∈ u, f q)
          (∏ q ∈ s \ u, f q))).card

/-- Uniformly bound the odd prime support shared by the two partial
unitary divisor sums from complementary blocks of prime powers. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ u ⊆ n.primeFactors,
    ((Nat.gcd (∏ q ∈ u, (q ^ n.factorization q + 1))
      (∏ q ∈ n.primeFactors \ u, (q ^ n.factorization q + 1))).primeFactors.erase 2).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H1 := by
  rintro hcut ⟨B, hB⟩
  refine ⟨2 * B, fun n hn => ?_⟩
  let s := n.primeFactors
  let f := fun q : ℕ => q ^ n.factorization q + 1
  let t := s.erase 2
  obtain ⟨u, hu, hc⟩ := hcut s t f fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
  let g := Nat.gcd (∏ q ∈ u, f q) (∏ q ∈ s \ u, f q)
  have hg : g ≠ 0 := by
    have hprod : (∏ q ∈ u, f q) ≠ 0 := prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero _
    exact fun h => hprod (Nat.gcd_eq_zero_iff.mp h).1
  have hsub : t.filter (fun p => p ∣ g) ⊆ g.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨ht, hd⟩ := mem_filter.mp hp
    obtain ⟨hne, hs⟩ := mem_erase.mp ht
    exact mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hs, hd, hg⟩⟩
  have heq : s.filter (fun p => p ≠ 2 ∧ 2 ≤ (s.filter (fun q => p ∣ f q)).card) =
      t.filter (fun p => 2 ≤ (s.filter (fun q => p ∣ f q)).card) := by
    ext p
    simp [t, and_assoc, and_left_comm, and_comm]
  change (s.filter _).card ≤ 2 * B
  rw [heq]
  exact hc.trans (Nat.mul_le_mul_left 2 ((card_le_card hsub).trans (hB n hn u hu)))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2
