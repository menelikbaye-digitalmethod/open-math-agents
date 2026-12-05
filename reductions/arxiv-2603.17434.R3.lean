import OMAStatements.S_arxiv_2603_17434

/-!
# Reduction arxiv-2603.17434.R3: prime `n` and composite `n`

Conjecture 3.3 of the paper says `|A(n)| ≤ 3` for every `n > 1`, where
`A(n) = {a : 1 ≤ a < n, n ∣ a² - 1, a ∣ n² - 1}`.

* `H1`: the bound for prime `n`. For a prime `p`, `p ∣ (a - 1)(a + 1)` with `1 ≤ a < p` forces
  `a = 1` or `a = p - 1`, so `|A(p)| ≤ 2`.
* `H2`: the bound for composite `n > 1`. This is the open part.

`main` is the case split on primality.
-/

-- Credit: @dogaozden

namespace OMA.R_arxiv_2603_17434_R3

/-- The conjecture for prime `n`. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3

/-- The conjecture for composite `n > 1` (open). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_17434.main := by
  intro h1 h2 n hn
  by_cases h : n.Prime
  · exact h1 n h
  · exact h2 n hn h

end OMA.R_arxiv_2603_17434_R3
