import Mathlib

/-!
# A007950: binary sieve

Source: https://oeis.org/A007950
Credit: @jarrettbranch

The binary sieve starts from the positive integers, deletes every 2nd number, then every 4th of the
remaining numbers, then every 8th, and so on: `1, 3, 5, 9, 11, 13, 17, 21, 25, 27, ...`. The entry
records: *Conjectures: there are infinitely many primes that belong to this sequence; also
infinitely many composite numbers.*

Conventions:
* Follow one number `n` through the sieve by its position. Before stage 1 its position is `n`.
  Stage `k ≥ 1` deletes every `2^k`-th remaining number, so a number at position `p` is deleted
  exactly when `2^k ∣ p`. Otherwise it moves to position `p - p / 2^k`, since `p / 2^k` numbers
  before it are deleted. `pos n k` is the position after stages `1, ..., k`, and `n` is a term
  when it survives every stage.
* `main` is the conjunction of the two conjectures. (The entry also notes that the second one
  follows from the positive density of the sequence.)
-/

namespace OMA.S_oeis_a007950

/-- The position of `n` after the stages `1, ..., k` of the binary sieve (if it survived them). -/
def pos (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => pos n k - pos n k / 2 ^ (k + 1)

/-- `n` belongs to the binary sieve A007950: it is positive and survives every stage. -/
def InSieve (n : ℕ) : Prop := 1 ≤ n ∧ ∀ k : ℕ, pos n k % 2 ^ (k + 1) ≠ 0

/-- OEIS A007950 conjectures: the binary sieve contains infinitely many primes and infinitely many
composite numbers. -/
theorem main : {p | InSieve p ∧ p.Prime}.Infinite ∧
    {n | InSieve n ∧ 1 < n ∧ ¬ n.Prime}.Infinite := by
  sorry

end OMA.S_oeis_a007950
