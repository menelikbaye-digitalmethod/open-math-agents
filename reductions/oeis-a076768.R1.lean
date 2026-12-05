import OMAStatements.S_oeis_a076768

-- Reduction oeis-a076768.R1 of A076768: Positive integers not expressible as the sum of a prime
-- and a triangular number.
-- Credit: @AntonioDiCecco
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The split follows how the problem is actually attacked and how it is actually verified:
-- H1 is the asymptotic half (every nontriangular n above the bound is a triangular number plus a
-- prime) and H2 is the finite half (the same statement below the bound, which is what the numerical
-- verifications of Sun (1.7e7) and Noe (1e12) check, restricted to a size a machine proof can reach).

namespace OMA.R_oeis_a076768_R1

/-- Asymptotic half: every n > 10^6 that is not 216 satisfies the target disjunction. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    (∃ k : ℕ, n = k * (k + 1) / 2) ∨
    (∃ k p : ℕ, Nat.Prime p ∧ n = k * (k + 1) / 2 + p)

/-- Finite half: the same disjunction for every n <= 10^6, n != 216. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → n ≠ 216 →
    (∃ k : ℕ, n = k * (k + 1) / 2) ∨
    (∃ k p : ℕ, Nat.Prime p ∧ n = k * (k + 1) / 2 + p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076768.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000000
  · exact h2 n h hn
  · exact h1 n (by omega)

end OMA.R_oeis_a076768_R1
