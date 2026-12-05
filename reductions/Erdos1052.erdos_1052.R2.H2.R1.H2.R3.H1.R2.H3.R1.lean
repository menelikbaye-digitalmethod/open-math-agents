import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H3
-- Credit: @survexman
--
-- Split by the size of (q-1)^j against 2^(k₀+1).
-- H1 (large ratio, set is in fact empty): Graham's bottom-up chain bound
--   (S. W. Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quart. 27 (1989) 317-322,
--   Lemmas 1-2).  Cancelling the squarefree N = 2^a+1 gives prod (1+p) = 2^m q^j prod E, E = S' minus primes of N,
--   so each e in E divides exactly one 1+p' and p' >= 2e-1: S' is a forest.  Every node lies on the upward chain
--   l = p_1 < p_2 < ... (p_{i+1} >= 2 p_i - 1) of a leaf l, a leaf has 1+l = 2^e q^i, and
--   prod over a chain of (1+1/p_i) <= (l+1)/(l-1).  Mersenne leaves (i = 0, distinct prime e) contribute
--   <= 2 * 4/3 * 16/15 * 64/63 * ... < 2.9; there are at most j leaves with i >= 1, each l >= 2q-1, each
--   contributing <= q/(q-1).  Hence q^j/2^(k₀-1) * 2^a/(2^a+1) = prod (1+1/p) < 2.9 (q/(q-1))^j, and with
--   2^a/(2^a+1) >= 4/5 this forces (q-1)^j < 3.625 * 2^(k₀-1) < 2^(k₀+1).
-- H2: the remaining window 2^(k₀-1) < q^j, (q-1)^j < 2^(k₀+1).

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    2 ^ (k₀ + 1) ≤ (q - 1) ^ j →
    {a : ℕ | k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1 - k₀) ∧
        ∀ p ∈ S', ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ q ^ j ∨ r ∈ S'}.Finite

def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    (q - 1) ^ j < 2 ^ (k₀ + 1) →
    {a : ℕ | k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1 - k₀) ∧
        ∀ p ∈ S', ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ q ^ j ∨ r ∈ S'}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H3 := by
  intro h1 h2 q k₀ j hq hq2 hk hj hlt
  by_cases h : 2 ^ (k₀ + 1) ≤ (q - 1) ^ j
  · exact h1 q k₀ j hq hq2 hk hj hlt h
  · exact h2 q k₀ j hq hq2 hk hj hlt (not_le.mp h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1
