import OMAStatements.S_arxiv_2511_05603

-- Reduction arxiv-2511.05603.R1 of Primes Between Squares -- Commentary on Appendix 8 of Laws Of Form
-- Credit: @richardhazinski-create
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split off the finite range: H1 is the statement for n ≤ 100, a finite computation
-- (explicit witnesses checked by a sound Boolean trial-division primality test); H2 is the open
-- part n > 100.

namespace OMA.R_arxiv_2511_05603_R1

/-- The finite range `n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 100 →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- The open part `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 100 < n →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_05603.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 100 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_arxiv_2511_05603_R1
