import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1

/-!
# Branch-node reduction for the simple-prime supplier forest

This file splits branch nodes by whether they divide the binary seed.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H1.R1.H3
-- Credit: @stoyanov-x
--
-- The branch-node count splits according to the first source of a branch node:
-- H1 bounds branch nodes that divide the binary seed, while H2 bounds branch
-- nodes supplied by another prime.  This separates root branching from descendant
-- branching in the supplier forest.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1_H3_R1

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    let F := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    (F.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 ≤ (F.filter (fun r => r ∣ 1 + p)).card)).card ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    let F := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    (F.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 ≤ (F.filter (fun r => r ∣ 1 + p)).card)).card ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1.H3 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨B1 + B2, ?_⟩
  intro n hn S hS hS2 hbad h3 haeven hq hsupp
  let F := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
  let Q : ℕ → Prop := fun p => 2 ≤ (F.filter (fun r => r ∣ 1 + p)).card
  have hsub : F.filter Q ⊆
      (F.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∧ Q p)) ∪
        (F.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ Q p)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    by_cases hdiv : p ∣ 2 ^ padicValNat 2 n + 1
    · exact Or.inl ⟨hp.1, hdiv, hp.2⟩
    · exact Or.inr ⟨hp.1, hdiv, hp.2⟩
  have hb1 := h1 n hn S hS hS2 hbad h3 haeven hq hsupp
  have hb2 := h2 n hn S hS hS2 hbad h3 haeven hq hsupp
  change (F.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∧ Q p)).card ≤ B1 at hb1
  change (F.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ Q p)).card ≤ B2 at hb2
  calc
    (F.filter Q).card ≤
        (F.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∧ Q p)).card +
          (F.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ Q p)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ B1 + B2 := Nat.add_le_add hb1 hb2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1_H3_R1
