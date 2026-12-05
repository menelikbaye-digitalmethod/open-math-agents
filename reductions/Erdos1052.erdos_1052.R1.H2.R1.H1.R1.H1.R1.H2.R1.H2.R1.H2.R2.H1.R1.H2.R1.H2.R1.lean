import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-!
Split the leaf with sixteen or more odd primes besides 3 by which of 47, 53, 71, 127 divides n. The
leaf already says that one of them does and that 47 excludes the other three, so the four cases
(47 | n alone; 53 | n without 47; 71 | n without 47 and 53; 127 | n without 47, 53, 71) cover it.
Each case keeps every premise of the leaf and adds its own memberships; the bound is the largest of
the four.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-- Case 47 | n (so 53, 71, 127 do not divide n). -/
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
    47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → ¬ 127 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

/-- Case 53 | n, 47 does not divide n. -/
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
    ¬ 47 ∣ n → 53 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

/-- Case 71 | n, neither 47 nor 53 divides n. -/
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
    ¬ 47 ∣ n → ¬ 53 ∣ n → 71 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

/-- Case 127 | n, none of 47, 53, 71 divides n. -/
def H4 : Prop :=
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
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro g1 g2 g3 g4
  obtain ⟨A1, h1⟩ := g1
  obtain ⟨A2, h2⟩ := g2
  obtain ⟨A3, h3⟩ := g3
  obtain ⟨A4, h4⟩ := g4
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n hn hk h3e h8 h262 hs hp h23 h31 x1 x2 x3 hex hc => ?_⟩
  obtain ⟨q, hq, hqn⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  by_cases a47 : 47 ∣ n
  · have := h1 n hn hk h3e h8 h262 hs hp h23 h31 a47 (fun h => x1 ⟨a47, h⟩)
      (fun h => x2 ⟨a47, h⟩) (fun h => x3 ⟨a47, h⟩) hc
    omega
  by_cases a53 : 53 ∣ n
  · have := h2 n hn hk h3e h8 h262 hs hp h23 h31 a47 a53 hc
    omega
  by_cases a71 : 71 ∣ n
  · have := h3 n hn hk h3e h8 h262 hs hp h23 h31 a47 a53 a71 hc
    omega
  have a127 : 127 ∣ n := by
    rcases hq with rfl | rfl | rfl | rfl
    · exact absurd hqn a47
    · exact absurd hqn a53
    · exact absurd hqn a71
    · exact hqn
  have := h4 n hn hk h3e h8 h262 hs hp h23 h31 a47 a53 a71 a127 hc
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
