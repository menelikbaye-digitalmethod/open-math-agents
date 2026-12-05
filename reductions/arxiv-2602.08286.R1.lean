import OMAStatements.S_arxiv_2602_08286

-- Reduction arxiv-2602.08286.R1 of Almost-primes in Sun's $x^2+ny^2$ conjecture
-- Credit: @richardhazinski-create
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split off the finite range: H1 is the statement for n ≤ 100, a finite computation
-- (explicit witnesses checked by a sound Boolean trial-division primality test); H2 is the open
-- part n > 100.

namespace OMA.R_arxiv_2602_08286_R1

/-- The finite range `n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

/-- The open part `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 100 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_08286.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 100 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_arxiv_2602_08286_R1
