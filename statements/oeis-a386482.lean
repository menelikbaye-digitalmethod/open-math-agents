import Mathlib

/-!
# OEIS A386482: EKG-like sequence preferring the closest smaller unused number

Source: https://oeis.org/A386482
Credit: Sudharsan Rajendiran

A386482 is defined by `a(1) = 1`, `a(2) = 2`; thereafter `a(n)` is either the greatest number
`k < a(n-1)` not already used such that `gcd(k, a(n-1)) > 1`, or if no such `k` exists then `a(n)`
is the smallest number `k > a(n-1)` not already used such that `gcd(k, a(n-1)) > 1` (offset 1).
The entry states the conjecture (from emails of Geoffrey Caveney) that every positive number
appears. We state: for every `k ≥ 1` there is `n ≥ 1` with `a(n) = k`.

Conventions: numbers are positive integers (so `k = 0` is never a candidate). `terms n` is the list
`[a(1), ..., a(n+2)]`; `next L` computes the term following the list `L` of previous terms, whose
last entry is `p = a(n-1)`: `below L` is the finset of candidates `0 < k < p` not in `L` with
`1 < gcd(k, p)`; if it is nonempty its maximum is taken, otherwise the least `k > p` not in `L`
with `1 < gcd(k, p)` (which exists, e.g. among the multiples of `p`; `p ≥ 2` always holds).
-/

namespace OMA.S_oeis_a386482

/-- Candidates below the last term `p` of `L`: `0 < k < p`, `k ∉ L`, `gcd(k, p) > 1`. -/
def below (L : List ℕ) : Finset ℕ :=
  (Finset.range (L.getLastD 0)).filter (fun k => 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k (L.getLastD 0))

/-- The term following the list `L` of previous terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if (below L).Nonempty then (below L).sup id
  else sInf {k : ℕ | L.getLastD 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k (L.getLastD 0)}

/-- `terms n = [a(1), ..., a(n+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => terms n ++ [next (terms n)]

/-- A386482(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

/-- Conjecture: every positive number appears in the sequence. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a386482
