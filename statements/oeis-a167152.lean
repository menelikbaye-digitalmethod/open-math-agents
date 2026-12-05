import Mathlib

/-!
# OEIS A167152: the conjectured formula for a self-referential digit-sum sequence

Source: https://oeis.org/A167152
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A167152 is the lexicographically earliest injective sequence of positive integers such that
`a(n) = A007953(a(a(n)))`, where A007953 is the sum of decimal digits
(`1, …, 9, 11, 29, 13, 49, 15, 69, 17, 89, 19, 199, 21, …`). The formula section reads: if
`n < 10` or `n` is in `{a(1), …, a(n-1)}`, then `a(n) = (n mod 9 + 1)*10^floor(n/9) - 1`;
otherwise, `a(n) = n+1` unless `n+1` occurred earlier in the sequence (and therefore is of the
form `k*10^m - 1`), in which case `a(n) = n+2` (conjectured). The conjectured second part is
stated here (the parenthetical remark is explanatory and not included).

Conventions:
* The sequence is `a : ℕ → ℕ` with offset 1 (`a 0` is ignored). `Valid a`: positive terms
  `a n` for `n ≥ 1`, injective on `n ≥ 1`, and `a n = digitSum (a (a n))` for all `n ≥ 1`.
* The entry explains "lexicographically earliest" as choosing each `a(n)` as the smallest
  positive integer not leading to a contradiction. It is formalized as: `a` is valid, and for
  every valid `b` and every `n ≥ 1`, if `b` agrees with `a` at indices `1, …, n-1` then
  `a n ≤ b n`.
* "Otherwise" means: `n ≥ 10` and `n` is not among `a 1, …, a (n-1)`.
-/

namespace OMA.S_oeis_a167152

/-- A007953: the sum of the decimal digits. -/
def digitSum (m : ℕ) : ℕ :=
  (Nat.digits 10 m).sum

/-- Positive, injective (on `n ≥ 1`), with `a n = digitSum (a (a n))`. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 1 ≤ a n) ∧ Set.InjOn a {n | 1 ≤ n} ∧
    ∀ n, 1 ≤ n → a n = digitSum (a (a n))

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ, Valid b → ∀ n, 1 ≤ n →
    (∀ i, 1 ≤ i → i < n → b i = a i) → a n ≤ b n

/-- The conjectured part of the formula: for `n ≥ 10` not occurring earlier, `a(n) = n + 1`
unless `n + 1` occurred earlier, in which case `a(n) = n + 2`. -/
theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n : ℕ, 10 ≤ n →
    (∀ j, 1 ≤ j → j < n → a j ≠ n) →
      ((∀ j, 1 ≤ j → j < n → a j ≠ n + 1) → a n = n + 1) ∧
      ((∃ j, 1 ≤ j ∧ j < n ∧ a j = n + 1) → a n = n + 2) := by
  sorry

end OMA.S_oeis_a167152
