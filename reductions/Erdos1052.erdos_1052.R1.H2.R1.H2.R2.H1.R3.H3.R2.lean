import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3

/-!
# Reduction of step H3 of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3

The target is a uniform bound on the number of Mersenne-like simple odd primes
in the unitary-perfect families carrying the rational and mod-4 invariants.
We split on the total number of distinct prime factors of n.

H1 is the target with one substantive extra premise, 7 ≤ n.primeFactors.card:
the large-support branch, which contains the open finiteness bottleneck.
Deleting that one premise recovers the target verbatim.  H2 is the proved
complementary bridge: for support below 7 the merged Subbarao-Warren lemma
finite_card_primeFactors makes each fixed-support class finite, so a finite
supremum gives a uniform bound.  main composes the branches with max.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3.H3
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3_H3_R2

/-- The open part: uniform bound on the large-support family 7 ≤ ω(n). -/
def H1 : Prop :=
∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2),
      2 ≤ (p + 1).factorization 2 ∧ p % 4 = 3) →
    7 ≤ n.primeFactors.card →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ K

/-- Proved bridge: small support ω(n) < 7 makes the family finite, hence bounded. -/
def H2 : Prop :=
∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2),
      2 ≤ (p + 1).factorization 2 ∧ p % 4 = 3) →
    ¬ 7 ≤ n.primeFactors.card →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ K

set_option maxHeartbeats 16000000 in
lemma small_support_bound : H2 := by
  classical
  have hk : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = k →
      ∀ S : Finset ℕ,
        (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ B := by
    intro k
    let s : Finset ℕ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).toFinset
    refine ⟨s.sup (fun n => (n.primeFactors.erase 2).card), ?_⟩
    intro n hn hcard S
    have hmem : n ∈ s := by
      simp [s, hn, hcard]
    have hMsub : (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)) ⊆ (n.primeFactors.erase 2) := by
      intro p hp
      have hp' : p ∈ (n.primeFactors.erase 2) \ S := (Finset.mem_filter.mp hp).1
      exact (Finset.mem_sdiff.mp hp').1
    exact (Finset.card_le_card hMsub).trans (Finset.le_sup (f := fun n => (n.primeFactors.erase 2).card) hmem)
  let B : ℕ → ℕ := fun k => Classical.choose (hk k)
  have hB : ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card = k →
      ∀ S : Finset ℕ,
        (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ B k := by
    intro k
    exact Classical.choose_spec (hk k)
  refine ⟨(Finset.range 7).sup B, ?_⟩
  intro n hn hsq S hS hS128 hSprod h4 h3 hN h24 hSne hsub hm4 hsmall
  have hlt : n.primeFactors.card < 7 := Nat.lt_of_not_ge hsmall
  have hmem : n.primeFactors.card ∈ Finset.range 7 := by
    simpa only [Finset.mem_range] using hlt
  exact (hB (n.primeFactors.card) n hn rfl S).trans (Finset.le_sup (f := B) hmem)

set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3.H3 := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  refine ⟨max K1 K2, ?_⟩
  intro n hn hsq S hS hS128 hSprod h4 h3 hN h24 hSne hsub hm4
  by_cases hbig : 7 ≤ n.primeFactors.card
  · exact (hK1 n hn hsq S hS hS128 hSprod h4 h3 hN h24 hSne hsub hm4 hbig).trans (Nat.le_max_left K1 K2)
  · exact (hK2 n hn hsq S hS hS128 hSprod h4 h3 hN h24 hSne hsub hm4 hbig).trans (Nat.le_max_right K1 K2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3_H3_R2
