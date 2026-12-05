import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R2

/-!
# Split unique-parent nodes by the dyadic part of their successor

The target counts primes `p` of the simple support that have a unique larger
successor.  This reduction separates `p = 3 mod 4`, where `p + 1` contains
exactly one factor of two, from `p != 3 mod 4`, where it contains at least two.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H3.R2.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R2_H2_R1

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => p % 4 = 3 ∧ ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => p % 4 ≠ 3 ∧ ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R2.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨K1 + K2, ?_⟩
  intro n hn ha hseed hnsq S hS hlarge hprod ha16 hdiv16 h3 h5 h7 h19 h13 hrest
  let P := (n.primeFactors.erase 2) \ S
  let Q : ℕ → Prop := fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
    (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
    ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r'
  have hsub : P.filter Q ⊆
      (P.filter (fun p => p % 4 = 3 ∧ Q p)) ∪
        (P.filter (fun p => p % 4 ≠ 3 ∧ Q p)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    by_cases hmod : p % 4 = 3
    · exact Or.inl ⟨hp.1, hmod, hp.2⟩
    · exact Or.inr ⟨hp.1, hmod, hp.2⟩
  have hb1 := h1 n hn ha hseed hnsq S hS hlarge hprod ha16 hdiv16 h3 h5 h7 h19 h13 hrest
  have hb2 := h2 n hn ha hseed hnsq S hS hlarge hprod ha16 hdiv16 h3 h5 h7 h19 h13 hrest
  change (P.filter (fun p => p % 4 = 3 ∧ Q p)).card ≤ K1 at hb1
  change (P.filter (fun p => p % 4 ≠ 3 ∧ Q p)).card ≤ K2 at hb2
  calc
    (P.filter Q).card ≤
        (P.filter (fun p => p % 4 = 3 ∧ Q p)).card +
          (P.filter (fun p => p % 4 ≠ 3 ∧ Q p)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ K1 + K2 := Nat.add_le_add hb1 hb2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R2_H2_R1
