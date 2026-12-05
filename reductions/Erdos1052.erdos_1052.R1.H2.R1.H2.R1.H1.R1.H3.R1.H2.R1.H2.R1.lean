import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Reduction of step H2 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1

The target is a uniform bound on the 2-adic valuation over the Fermat-layer
family of unitary perfect numbers.  We split on the total number of distinct
prime factors of n.

H1 is the target with one substantive extra premise, `7 ≤ n.primeFactors.card`:
the large-support branch, which contains the open finiteness bottleneck.
Deleting that one premise recovers the target verbatim.  H2 is the proved
complementary bridge: Subbarao--Warren's finite_card_primeFactors makes every
fixed small-support class finite, so a finite supremum bounds the valuation.
main composes the two branches with max.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-- The open part: uniform bound on the large-support family 7 ≤ ω(n). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
      31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
      607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
      ¬ 3967 ∣ n →
      (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p = 2 ∨
        p ∈ ({3,5,7,19,31,223,607} : Finset ℕ)) →
      ∀ s m : ℕ, 6 ≤ s → Odd m → padicValNat 2 n = 2^s * m →
      (s = 6 → ¬ 3 ∣ m) →
      (∃ r ∈ S, r % 3 = 2 ∧ r ∣ Nat.fermatNumber s ∧ ∃ b, r = b * 2^(s+2) + 1) →
      7 ≤ n.primeFactors.card →
      padicValNat 2 n ≤ A

/-- Proved bridge: small support ω(n) < 7 makes the family finite, hence bounded. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
      31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
      607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
      ¬ 3967 ∣ n →
      (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p = 2 ∨
        p ∈ ({3,5,7,19,31,223,607} : Finset ℕ)) →
      ∀ s m : ℕ, 6 ≤ s → Odd m → padicValNat 2 n = 2^s * m →
      (s = 6 → ¬ 3 ∣ m) →
      (∃ r ∈ S, r % 3 = 2 ∧ r ∣ Nat.fermatNumber s ∧ ∃ b, r = b * 2^(s+2) + 1) →
      ¬ 7 ≤ n.primeFactors.card →
      padicValNat 2 n ≤ A

set_option maxHeartbeats 16000000 in
lemma small_support_bound : H2 := by
  classical
  have hk : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card = k → padicValNat 2 n ≤ B := by
    intro k
    let s : Finset ℕ := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).toFinset
    refine ⟨s.sup (fun n => padicValNat 2 n), ?_⟩
    intro n hn hcard
    have hmem : n ∈ s := by simp [s, hn, hcard]
    exact Finset.le_sup (f := fun n => padicValNat 2 n) hmem
  let B : ℕ → ℕ := fun k => Classical.choose (hk k)
  have hB : ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card = k → padicValNat 2 n ≤ B k := by
    intro k
    exact Classical.choose_spec (hk k)
  refine ⟨(Finset.range 7).sup B, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h223
    n433 n991 n1213 n1783 n3967 h2100 s m hs6 hm heq hs6not hex hsmallsupp
  have hlt : n.primeFactors.card < 7 := Nat.lt_of_not_ge hsmallsupp
  have hmem : n.primeFactors.card ∈ Finset.range 7 := by
    simpa only [Finset.mem_range] using hlt
  exact (hB (n.primeFactors.card) n h rfl).trans (Finset.le_sup (f := B) hmem)

set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  refine ⟨max K1 K2, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h223
    n433 n991 n1213 n1783 n3967 h2100 s m hs6 hm heq hs6not hex
  by_cases hbig : 7 ≤ n.primeFactors.card
  · exact (hK1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
      h607 h223 n433 n991 n1213 n1783 n3967 h2100 s m hs6 hm heq hs6not hex hbig).trans
      (Nat.le_max_left K1 K2)
  · exact (hK2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
      h607 h223 n433 n991 n1213 n1783 n3967 h2100 s m hs6 hm heq hs6not hex hbig).trans
      (Nat.le_max_right K1 K2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
