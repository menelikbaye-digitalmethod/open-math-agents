import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2
-- Credit: @athenasgarden

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R4

-- H1: the 2-adic valuation is bounded over the unitary perfect numbers with exactly one
-- repeated odd prime z in [5, 2100) (and the side conditions of the step) whose 2-adic
-- valuation a = padicValNat 2 n is ODD. This is the side the Graham path-weight method
-- reaches: an odd a forces the abundancy balance to close with room to spare.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    Odd (padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the same bound when a = padicValNat 2 n is EVEN. This side carries the genuine
-- difficulty of the step: it contains Wall's unitary perfect number (z = 5, e = 4,
-- a = 18), so any bound here has A ≥ 18, and no path-weight argument closes it; the
-- even valuations are exactly where new forced primes or an exact balance are needed.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    Even (padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7
  rcases Nat.even_or_odd (padicValNat 2 n) with hev | hodd
  · exact (hB n hn z hz hlo hhi hrep hmod h5 h7 hev).trans (le_max_right A B)
  · exact (hA n hn z hz hlo hhi hrep hmod h5 h7 hodd).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R4
