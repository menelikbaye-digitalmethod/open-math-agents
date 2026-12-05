import Mathlib

/-!
# A336597: a(n) is the least number k of the form (the number of nonnegative bases m < n such that m^k == m (mod n))/(the number of nonnegative bases m < n such that -m^k == m (mod n)) dividing n, or 0 if no such k exists.

Source: https://oeis.org/A336597
Credit: @sobrien032

Definition (Juri-Stepan Gerasimov, 2020, OEIS revision 31, offset `1,3`): the first index is
`n = 1`, and the third listed term is the first with absolute value greater than 1.
The least qualifying exponent is `a(n)`, with `a(n) = 0` if none exists. A qualifying
exponent `k` is a positive divisor of `n`, which gives `1 ≤ k ≤ n` at every index. The history
confirms this exponent interval. Both counts include all bases `0 ≤ m < n` and use integer
congruence modulo `n`. The minus sign negates `m^k`. The denominator counts at least the base
`m = 0` for every such `n` and `k`, including `n = 1`. The quotient is exact: `k` times the
denominator must equal the numerator.

Conjecture: For each natural number n, either there is a divisor k of the form (the number of nonnegative bases m < n such that m^k == m (mod n))/(the number of nonnegative bases m < n such that -m^k == m (mod n)) and it is unique, or it does not exist.

Here natural numbers `n` are read as the positive indices of the entry. This is the entry's
only conjecture. The separate comment about the range checked is a report of computation.
-/

namespace OMA.S_oeis_a336597

/-- The number of bases `0 ≤ m < n` for which `m^k ≡ m` modulo `n`. -/
def positiveCount (n k : ℕ) : ℕ :=
  ((Finset.range n).filter fun (m : ℕ) => Int.ModEq (n : ℤ) ((m : ℤ) ^ k) (m : ℤ)).card

/-- The number of bases `0 ≤ m < n` for which `−m^k ≡ m` modulo `n`. -/
def negativeCount (n k : ℕ) : ℕ :=
  ((Finset.range n).filter fun (m : ℕ) => Int.ModEq (n : ℤ) (-((m : ℤ) ^ k)) (m : ℤ)).card

/-- A positive divisor equal to the exact quotient of the two counts. -/
def Qualifies (n k : ℕ) : Prop :=
  0 < k ∧ k ∣ n ∧ negativeCount n k ≠ 0 ∧ positiveCount n k = k * negativeCount n k

open Classical in
/-- A336597(n) at indices `n ≥ 1`: the least qualifying exponent, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, Qualifies n k then Nat.find h else 0

/-- At each index there is a unique qualifying exponent or there is none. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ((∃! k : ℕ, Qualifies n k) ∨ ¬ ∃ k : ℕ, Qualifies n k) := by
  sorry

end OMA.S_oeis_a336597
