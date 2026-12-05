import OMAStatements.S_oeis_a097977

-- Reduction oeis-a097977.R1 of A097977: for every n ≥ 1 some prime p has p + n squarefree with exactly n prime factors.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `n = 6`. `H1` is the finite range `1 ≤ n ≤ 6`, with the least primes
`p = 2, 13, 67, 1151, 9277, 1616609` (`p + n = 3, 15, 70, 1155, 9282, 1616615`). `H2` is the open
tail `n > 6`: it asks for primes `p` with `p + n` squarefree with exactly `n` prime factors, a
prime-values-in-sparse-sets question beyond current sieve results.
-/

namespace OMA.R_oeis_a097977_R1

/-- The conjecture for `1 ≤ n ≤ 6`, with explicit witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n

/-- The open tail `n > 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097977.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 6
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a097977_R1
