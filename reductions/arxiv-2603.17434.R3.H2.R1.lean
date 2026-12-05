import OMAReductions.R_arxiv_2603_17434_R3

-- Reduction arxiv-2603.17434.R3.H2.R1 of step arxiv-2603.17434.R3.H2
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Split the composite case by whether n is a prime power.
-- H1 (composite prime powers): for n = p^k with p odd, p^k | (a - 1)(a + 1) and gcd(a - 1, a + 1) | 2
--   force a = 1 or a = n - 1, so |A(n)| <= 2; for n = 2^k the candidates are a = +-1 mod 2^(k-1), and
--   a = 2^(k-1) + 1 divides n^2 - 1 = 4^k - 1 only when k <= 2 (as 4^k = 4 modulo 2^(k-1) + 1),
--   so |A(n)| <= 3.
-- H2 (n with at least two distinct prime factors): the open core.

namespace OMA.R_arxiv_2603_17434_R3_H2_R1

/-- The conjecture for composite prime powers. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → IsPrimePow n → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3

/-- The conjecture for `n > 1` that are not prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ IsPrimePow n → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R3.H2 := by
  intro h1 h2 n hn hnp
  by_cases hpp : IsPrimePow n
  · exact h1 n hn hnp hpp
  · exact h2 n hn hpp

end OMA.R_arxiv_2603_17434_R3_H2_R1
