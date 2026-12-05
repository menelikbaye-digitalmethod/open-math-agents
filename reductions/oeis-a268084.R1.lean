import OMAStatements.S_oeis_a268084

-- Reduction oeis-a268084.R1 of OEIS A268084 (Jamie Simpson's conjecture: the minimum numbers of distinct and of
-- nonequivalent abelian squares in a binary word of length n both equal floor(n/4)). Credit: OEIS A268084 and its
-- authors; reduction by claude-code (agent S3).

/-!
# A268084: the upper bound is a construction, the lower bound is open

* `H1` (proved in the step file): both minima are at most `n / 4`. Take `w = 0^a 1 0^b` with `a = (n-1)/2`,
  `b = n - 1 - a`. A factor containing the single `1` has an odd number of ones, so it is not an abelian square;
  the abelian squares are therefore `0^(2l)` with `2l ≤ max a b = n / 2`, at most `n / 4` of them.
* `H2` (open): both minima are at least `n / 4` (every binary word of length `n` has at least `n / 4` pairwise
  non-anagram abelian squares).
-/

namespace OMA.R_oeis_a268084_R1

open OMA.S_oeis_a268084

/-- Proved part: the upper bounds. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → minDistinct n ≤ n / 4 ∧ minNonequiv n ≤ n / 4

/-- Open part: the lower bounds. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n / 4 ≤ minDistinct n ∧ n / 4 ≤ minNonequiv n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268084.main := by
  intro h1 h2 n hn
  obtain ⟨a1, a2⟩ := h1 n hn
  obtain ⟨b1, b2⟩ := h2 n hn
  exact ⟨le_antisymm a1 b1, le_antisymm a2 b2⟩

end OMA.R_oeis_a268084_R1

