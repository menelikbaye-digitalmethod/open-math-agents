import Mathlib

/-!
# A383941: smallest unused number coprime to the previous term and to the sum so far

Source: https://oeis.org/A383941
Credit: @jarrettbranch

A383941 is `a(0) = 0`; for `n >= 1`, `a(n)` is the smallest positive integer not already in the
sequence that is coprime to both `a(n-1)` and the sum of all preceding terms:
`0, 1, 2, 5, 3, 4, 7, 9, 8, 11, ...`. The entry records:
*Conjecture: This is a permutation of the nonnegative integers.*

Conventions:
* `terms n` is the list `[a(0), ..., a(n)]` and `a n` is its last entry. The next term is the least
  positive `m` not in the list with `gcd(m, a(n)) = 1` and `gcd(m, a(0) + ... + a(n)) = 1`. A large
  prime always qualifies, so `sInf` is the actual minimum. (Since `gcd(m, 0) = m`, the first step
  forces `a(1) = 1`, as in the data.)
* The sequence is injective by construction, so being a permutation of the nonnegative integers
  means every `m ≥ 0` occurs. `main` states this.
-/

namespace OMA.S_oeis_a383941

/-- `terms n = [a(0), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ m ∉ L ∧ Nat.Coprime m (L.getLast?.getD 0) ∧ Nat.Coprime m L.sum}]

/-- `a n`, the `n`-th term of A383941. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLast?.getD 0

/-- OEIS A383941 conjecture: the sequence is a permutation of the nonnegative integers, i.e. every
nonnegative integer occurs. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a383941
