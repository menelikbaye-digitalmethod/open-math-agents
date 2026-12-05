import Mathlib

/-!
# A195307: Where records occur in A129308 and also in A195155.

Source: https://oeis.org/A195307 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

A129308(n) is the number of positive integers `k` such that `k*(k+1)` divides `n`, that is, the
number of oblong numbers dividing `n`. A195307 lists the integers whose number of oblong divisors
sets a new record: 1, 2, 6, 12, 60, 180, 360, 420, 840, 1260, 2520, 5040, 13860, ... The entry
records (David A. Corneth, Apr 14 2021):

  Conjecture: for each term k > 1 in the sequence there exists prime p such that k/p is in the
  sequence.

What is stated here is that conjecture.

Reading of the source.
* `oblongCount n` counts the `k >= 1` with `k * (k + 1)` dividing `n`. Such a `k` is at most `n`
  when `n >= 1`, so the count is taken over `k` in `1..n`.
* `n >= 1` is a record when `oblongCount m < oblongCount n` for every `1 <= m < n`. The first term
  `1` is a record with count 0 (there is nothing before it), as in the entry; A195155 = A129308 + 1
  has the same record positions.
* `k/p` in the sequence requires `p` to divide `k`, which is stated explicitly.
* Control: the records up to 200000 are 1, 2, 6, 12, 60, 180, 360, 420, 840, 1260, 2520, 5040,
  13860, 27720, 55440, 83160, 166320, matching the entry, and the conjecture holds for them.
-/

namespace OMA.S_oeis_a195307

/-- A129308(n): the number of `k ≥ 1` such that `k * (k + 1)` divides `n`. -/
def oblongCount (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun k => k * (k + 1) ∣ n).card

/-- `n` is a term of A195307: its number of oblong divisors exceeds that of every smaller positive
integer. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → oblongCount m < oblongCount n

/-- Corneth's conjecture: every record `k > 1` has a prime divisor `p` with `k / p` a record. -/
theorem main : ∀ k : ℕ, 1 < k → IsRecord k → ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ IsRecord (k / p) := by
  sorry

end OMA.S_oeis_a195307
