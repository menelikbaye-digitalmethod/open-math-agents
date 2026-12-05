import OMAStatements.S_arxiv_2512_22413

-- Reduction arxiv-2512.22413.R1 of Sierpinski's Hypothesis H1
-- Credit: @richardhazinski-create
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split off the finite range: H1 is the statement for n ≤ 60, a finite computation
-- (explicit witnesses checked by a sound Boolean trial-division primality test); H2 is the open
-- part n > 60.

namespace OMA.R_arxiv_2512_22413_R1

/-- The finite range `n ≤ 60`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 60 →
    ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (n * (n - i) + j).Prime

/-- The open part `n > 60`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 60 < n →
    ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (n * (n - i) + j).Prime

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2512_22413.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 60 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_arxiv_2512_22413_R1
