import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Split case H4 of the 47/53/71/127 split by the membership of 524287, 1048573.
Each hypothesis is the case with one membership pattern added; the bound is the largest.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H4_R1

/-- pattern 524287 ∣ n, 1048573 ∣ n -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    ¬ 47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    524287 ∣ n → 1048573 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

/-- pattern 524287 ∣ n, 1048573 ∤ n -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    ¬ 47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    524287 ∣ n → ¬ 1048573 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

/-- pattern 524287 ∤ n -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    ¬ 47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    ¬ 524287 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H4 := by
  intro g1 g2 g3
  obtain ⟨A1, h1⟩ := g1
  obtain ⟨A2, h2⟩ := g2
  obtain ⟨A3, h3⟩ := g3
  refine ⟨(max (max A1 A2) A3), fun n hn hk h3e h8 h262 hs hp h23 h31 x0 x1 x2 x3 hc => ?_⟩
  by_cases e524287 : 524287 ∣ n
  · skip
    by_cases e1048573 : 1048573 ∣ n
    · skip
      have := h1 n hn hk h3e h8 h262 hs hp h23 h31 x0 x1 x2 x3 e524287 e1048573 hc
      omega
    · skip
      have := h2 n hn hk h3e h8 h262 hs hp h23 h31 x0 x1 x2 x3 e524287 e1048573 hc
      omega
  · skip
    have := h3 n hn hk h3e h8 h262 hs hp h23 h31 x0 x1 x2 x3 e524287 hc
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H4_R1
