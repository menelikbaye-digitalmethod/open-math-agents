import Mathlib

/-!
# OEIS A293453: Zumkeller numbers `k` with `σ(k)/2` also Zumkeller

Source: https://oeis.org/A293453
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the Zumkeller numbers `k` such that `σ(k)/2` is a Zumkeller number (offset 1:
`6, 24, 28, 42, 54, 56, 60, 78, …`). A Zumkeller number (A083207) is one whose divisors can be
partitioned into two disjoint sets with equal sum (e.g. for `24`:
`1 + 2 + 3 + 4 + 8 + 12 = 6 + 24 = 30`, and `σ(24)/2 = 30` is also Zumkeller). The entry states the
conjecture: any four consecutive Zumkeller numbers include at least one term of the present
sequence (verified for the first `10^5` Zumkeller numbers).

Conventions:
* `n` is Zumkeller when some subset `S` of `Nat.divisors n` has the same sum as its complement;
  then `σ(n)` is even and each part sums to `σ(n)/2`. (`0` has no divisors in Mathlib and would
  qualify vacuously, so Zumkeller numbers are taken with `n ≥ 1`.)
* The Zumkeller numbers in increasing order are `Nat.nth IsZumkeller j`, `j = 0, 1, …`; four
  consecutive ones are those with indices `j, j + 1, j + 2, j + 3`.
-/

namespace OMA.S_oeis_a293453

/-- `n ≥ 1` is a Zumkeller number: its divisors split into two sets with equal sums. -/
def IsZumkeller (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ S ⊆ n.divisors, ∑ d ∈ S, d = ∑ d ∈ n.divisors \ S, d

/-- `k` is a term: `k` and `σ(k)/2` are Zumkeller numbers. -/
def IsTerm (k : ℕ) : Prop :=
  IsZumkeller k ∧ IsZumkeller ((∑ d ∈ k.divisors, d) / 2)

/-- The conjecture stated in the entry: among any four consecutive Zumkeller numbers there is a
term of A293453. -/
theorem main : ∀ j : ℕ, ∃ i < 4, IsTerm (Nat.nth IsZumkeller (j + i)) := by
  sorry

end OMA.S_oeis_a293453
