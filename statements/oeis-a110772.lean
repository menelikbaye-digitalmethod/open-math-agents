import Mathlib

/-!
# A110772: Beginning with 2, least number not occurring earlier such that every partial concatenation is prime.

Source: https://oeis.org/A110772
Credit: @jsnider3

Formalizes the conjecture recorded in A110772: every odd number not divisible by 5 is a member.

Conventions:
* `concat c m` is the number whose decimal representation is that of `c` followed by that of `m`,
  i.e. `c * 10 ^ (number of decimal digits of m) + m`. The terms are positive integers: with
  `Nat.digits 10 0 = []` the formula would give `concat c 0 = c`, which is prime, so the search for
  the next term is restricted to `m > 0` (`0` is not a term, as `c * 10` is never prime).
* `state k` records the first `k + 1` terms and the concatenation of all of them. It starts with the
  single term `2`. The next term is the least positive integer `m` that has not occurred earlier such
  that appending `m` keeps the concatenation prime. If no such `m` exists the sequence stops, and
  `state` is `none` from then on (the conjecture then fails for every number never reached).
* Being a member of the sequence means occurring among the terms recorded at some stage.
* The recursion reproduces the 60 terms listed in the entry (checked with a separate program using a
  Miller-Rabin test on the concatenations).
-/

namespace OMA.S_oeis_a110772

/-- The decimal concatenation of `c` and `m`. -/
def concat (c m : ℕ) : ℕ := c * 10 ^ (Nat.digits 10 m).length + m

/-- The terms so far and their concatenation, after `k` greedy steps starting from `2`. -/
noncomputable def state : ℕ → Option (List ℕ × ℕ)
  | 0 => some ([2], 2)
  | k + 1 => by
    classical
    exact match state k with
      | none => none
      | some (L, c) =>
        if h : ∃ m : ℕ, 0 < m ∧ m ∉ L ∧ (concat c m).Prime then
          some (L ++ [Nat.find h], concat c (Nat.find h))
        else none

/-- The conjecture recorded in A110772: every odd number not divisible by 5 is a member. -/
theorem main : ∀ m : ℕ, Odd m → ¬ 5 ∣ m →
    ∃ k : ℕ, ∃ L : List ℕ, ∃ c : ℕ, state k = some (L, c) ∧ m ∈ L := by
  sorry

end OMA.S_oeis_a110772
