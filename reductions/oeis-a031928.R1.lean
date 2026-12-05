import OMAStatements.S_oeis_a031928

-- Reduction oeis-a031928.R1 of A031928: primes followed by a gap of 10.
-- Credit: @alpofreely
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of two independent conjectures of Kholdi and Firoozbakht: that the
-- primes followed by a gap of `10` are infinite, and the Firoozbakht-type inequality for that
-- sequence.

namespace OMA.R_oeis_a031928_R1

open OMA.S_oeis_a031928

/-- Infinitely many primes are followed by a gap of `10`. -/
def H1 : Prop := {p : ℕ | P p}.Infinite

/-- Firoozbakht's inequality for the sequence: `a(n+1) < a(n)^(1 + 1/n)` for `n ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031928.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a031928_R1
