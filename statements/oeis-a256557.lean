import Mathlib

/-!
# OEIS A256557: a(n) = A166133(n)^2 - 1

Source: https://oeis.org/A256557
Credit: Sudharsan Rajendiran

A166133 starts `1, 2, 4`; thereafter the next term is the smallest divisor of `a(n)^2 - 1` that has
not yet appeared in the sequence. A256557(n) = A166133(n)^2 - 1 (offset 1). The entry remarks that
since A166133 is conjectured to be a permutation of the natural numbers, this sequence is
conjectured to be a permutation of all numbers of the form `n^2 - 1`. We state this: the
construction never stops (an unused divisor always exists), and every number `m^2 - 1` with
`m ≥ 1` occurs as a term (the terms are distinct by construction).

Conventions: `tab k` is the list of the first `k + 3` terms of A166133; `b n` is A166133(n) and
`a n = b(n)^2 - 1`, for `n ≥ 1`.
-/

namespace OMA.S_oeis_a256557

/-- The unused divisors of `x^2 - 1`, where `x` is the last term of `l`. -/
def cand (l : List ℕ) : Set ℕ :=
  {d : ℕ | d ∣ l.getLastD 0 ^ 2 - 1 ∧ d ∉ l}

/-- The first `k + 3` terms of A166133. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1, 2, 4]
  | k + 1 => tab k ++ [sInf (cand (tab k))]

/-- A166133(n), for `n ≥ 1`. -/
noncomputable def b (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

/-- A256557(n) = A166133(n)^2 - 1. -/
noncomputable def a (n : ℕ) : ℕ := b n ^ 2 - 1

theorem main :
    (∀ k : ℕ, (cand (tab k)).Nonempty) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2 - 1) := by
  sorry

end OMA.S_oeis_a256557
