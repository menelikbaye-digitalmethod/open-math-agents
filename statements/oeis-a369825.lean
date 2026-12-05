import Mathlib

/-!
# OEIS A369825: direct prime entry when the radical quotient is one

Source: https://oeis.org/A369825, comment (i).
Michael De Vlieger's notes: https://oeis.org/A369825/a369825.txt, §4(i).
OEIS text and data: OEIS Foundation, CC BY-SA 4.0.
Credit: @AlfredMelson

The source uses one-based indices and the initial terms `a(1) = 1`, `a(2) = 2`.
At step `n ≥ 3`, divide the radical of the product of all previous terms by
the radical of `a(n-2)`; choose the least positive unused multiple of that quotient.
`history n` contains exactly the first `n` terms. The value `a 0 = 0` is only
an indexing convention and never occurs in a history or the conjecture's range.

The minimization is nonempty on every reachable history: all its terms are positive,
its second-last term divides its product, and hence the denominator radical divides
the numerator radical. The quotient `w` is therefore positive, and
`w * (history.sum + 1)` is a positive multiple larger than every term in the history.

The conjecture includes both assertions in source comment (i): the next term is the
least prime absent from the history, and no previous term is divisible by that prime.
It does not assert that this case occurs again after the examples producing 3, 5, 7.
-/

namespace OMA.S_oeis_a369825

open UniqueFactorizationMonoid

/-- The source's `rad(r(n)) / rad(a(n-2))`, for the list of previous terms. -/
noncomputable def quotient (l : List ℕ) : ℕ :=
  radical l.prod / radical (l[l.length - 2]!)

/-- The least positive multiple of the quotient not already in the history. -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l}

/-- The first `n` terms, with the two prescribed seeds followed by the greedy rule. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let l := history n
    l ++ [if n = 0 then 1 else if n = 1 then 2 else nextTerm l]

/-- The one-based sequence; the index-zero value is unused. -/
noncomputable def a (n : ℕ) : ℕ := (history n).getLastD 0

theorem main : ∀ n : ℕ, 3 ≤ n →
    radical (a (n - 2)) = radical ((history (n - 1)).prod) →
    IsLeast {p : ℕ | p.Prime ∧ p ∉ history (n - 1)} (a n) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ a n ∣ a j := by
  sorry

end OMA.S_oeis_a369825
