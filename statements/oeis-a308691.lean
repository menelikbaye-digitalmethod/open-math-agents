import Mathlib

/-!
# OEIS A308691: record minimum fraction of zeros in 2^k

Source: https://oeis.org/A308691
Credit: @max-otc

Conjecture: A308691 has no terms beyond 229, i.e. no k > 229 is a term.
Terms are the k in A320601 (2^k has a decimal digit 0) such that the fraction
(number of zeros in 2^k) / (number of digits of 2^k) is strictly smaller than
that fraction for every smaller k in A320601 (a strict record minimum).
Not stated here: the finite list of known terms (only the conjectured bound is stated).
-/

namespace OMA.S_oeis_a308691

/-- Number of zero digits in the decimal expansion of 2^k. -/
abbrev zeros (k : ℕ) : ℕ := (Nat.digits 10 (2 ^ k)).count 0

/-- Number of decimal digits of 2^k. -/
abbrev len (k : ℕ) : ℕ := (Nat.digits 10 (2 ^ k)).length

/-- Fraction of zero digits in 2^k. -/
abbrev frac (k : ℕ) : ℚ := (zeros k : ℚ) / (len k : ℚ)

/-- k is in A320601 and its zero fraction is a strict record minimum among smaller such k. -/
abbrev P (k : ℕ) : Prop :=
  0 < zeros k ∧ ∀ j, j < k → 0 < zeros j → frac k < frac j

theorem main : ∀ k : ℕ, 229 < k → ¬ P k := by
  sorry

end OMA.S_oeis_a308691
