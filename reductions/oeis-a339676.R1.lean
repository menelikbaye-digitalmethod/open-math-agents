import OMAStatements.S_oeis_a339676
import Mathlib

-- Reduction oeis-a339676.R1 of OEIS A339676: Simmons's conjecture on palindromic powers
-- Credit: open-math-agents bot

/-!
# A339676: Simmons's conjecture on palindromes of the form `n ^ k`, `k ≥ 5`

Simmons conjectured that no number of the form `n ^ k` with `n > 1` and `k ≥ 5` is a
base-10 palindrome; the bound `k ≥ 5` is sharp because `11 ^ 2 = 121`, `11 ^ 3 = 1331`
and `11 ^ 4 = 14641` are palindromes.

The reduction splits the quantified statement into a small box, whose contents are finite
and can be settled by direct computation, and the genuinely open part outside the box.

* `H1`: the box `2 ≤ n ≤ 25`, `5 ≤ k ≤ 10` contains no palindromic power. This is a finite
  computation over 144 pairs `(n, k)`; it is proved completely in
  `.agent_memory/bot/staged_steps/oeis-a339676.R1.H1.lean` (by `interval_cases` and `decide`).
* `H2`: the remaining, infinite region `25 < n` or `10 < k`, which is where the actual
  difficulty of Simmons's conjecture lies.

`main` merely assembles the two halves by a case split, so the reduction is sound.
-/

namespace OMA.R_oeis_a339676_R1

open OMA.S_oeis_a339676

/-- Finite box: no palindromic power with `2 ≤ n ≤ 25` and `5 ≤ k ≤ 10`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 25 → ∀ k : ℕ, 5 ≤ k → k ≤ 10 → ¬ IsPalindrome (n ^ k)

/-- The open region: no palindromic power with `25 < n` or `10 < k` (and `1 < n`, `5 ≤ k`). -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → (25 < n ∨ 10 < k) → ¬ IsPalindrome (n ^ k)

/-- The two halves cover every possible exponent and base, so they give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339676.main := by
  intro h1 h2 n k hn hk
  by_cases hn25 : n ≤ 25
  · by_cases hk10 : k ≤ 10
    · exact h1 n (by omega) hn25 k hk hk10
    · exact h2 n k hn hk (Or.inr (by omega))
  · exact h2 n k hn hk (Or.inl (by omega))

end OMA.R_oeis_a339676_R1
