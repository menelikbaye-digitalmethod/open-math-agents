import Mathlib

/-!
# A230515: `n*(n+1) - 1` a Sophie Germain prime

Source: https://oeis.org/A230515
Credit: @trnorga

A230515 lists the `n` for which `n*(n+1) - 1` is a Sophie Germain prime, i.e. for which both
`n*(n+1) - 1` and `2*(n*(n+1) - 1) + 1 = 2*n*(n+1) - 1` are prime. This is the entry's own test
(Mathematica: `q[n_] := PrimeQ[n(n+1)-1] && PrimeQ[2n(n+1)-1]`).

The entry states only that it is interesting because of the conjecture associated with A230514, which
reads `a(n) > 0 for all n > 5`, where `a(n)` is the number of ways to write `n = a + b + c` with
`0 < a <= b <= c` and `a*(a+1)-1`, `b*(b+1)-1`, `c*(c+1)-1` all Sophie Germain primes. Those
summands are precisely the terms of A230515, so the conjecture is stated here in terms of this
sequence: every `n > 5` is a sum of three of its terms.
-/

namespace OMA.S_oeis_a230515

/-- `n` is a term of A230515: `n*(n+1) - 1` is a Sophie Germain prime. -/
def IsTerm (n : ℕ) : Prop := (n * (n + 1) - 1).Prime ∧ (2 * (n * (n + 1) - 1) + 1).Prime

/-- Conjecture (A230514): every `n > 5` is a sum of three terms of this sequence. -/
theorem main :
    ∀ n : ℕ, 5 < n →
      ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
        IsTerm a ∧ IsTerm b ∧ IsTerm c := by
  sorry

end OMA.S_oeis_a230515
