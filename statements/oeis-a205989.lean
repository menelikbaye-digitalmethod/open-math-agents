import Mathlib

/-!
# OEIS A205989: smallest prime at least 10^n with primitive root 10

Source: https://oeis.org/A205989
Credit: Sudharsan Rajendiran

A205989(n) is the smallest prime `p ≥ 10^n` with primitive root 10. David W. Wilson (Feb 2012) notes
that the decimal expansion of `1/a(n)` includes every possible block of `n` digits, and conjectures
that `a(n)` is the smallest value with this property. We state the conjecture for `n ≥ 1` (for
`n = 0` the empty block occurs in every expansion, so the smallest value would trivially be `1`):
whenever `p` is the smallest prime `≥ 10^n` with primitive root 10 (its existence for all `n` would
follow from Artin's conjecture, so we assume it), `p` is the least positive integer `k` such that
every block of `n` decimal digits occurs in the decimal expansion of `1/k`.

Conventions: `10` is a primitive root modulo `p` when `orderOf (10 : ZMod p) = p - 1`; the `i`-th
digit after the decimal point of `1/k` is `(10^i / k) % 10` (`i ≥ 1`); a block is `b : Fin n → ℕ`
with all entries `< 10` (leading zeros allowed), and it occurs if for some `j ≥ 1` the digits at
positions `j, ..., j + n - 1` are `b 0, ..., b (n - 1)`.
-/

namespace OMA.S_oeis_a205989

/-- The `i`-th decimal digit after the point of `1/k`. -/
def digit (k i : ℕ) : ℕ := (10 ^ i / k) % 10

/-- Every block of `n` decimal digits occurs in the decimal expansion of `1/k`. -/
def AllBlocks (n k : ℕ) : Prop :=
  ∀ b : Fin n → ℕ, (∀ t, b t < 10) → ∃ j : ℕ, 1 ≤ j ∧ ∀ t : Fin n, digit k (j + t) = b t

/-- The primes `q ≥ 10^n` with primitive root 10. -/
def Cands (n : ℕ) : Set ℕ := {q | q.Prime ∧ 10 ^ n ≤ q ∧ orderOf (10 : ZMod q) = q - 1}

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, IsLeast (Cands n) p →
    IsLeast {k : ℕ | 0 < k ∧ AllBlocks n k} p := by
  sorry

end OMA.S_oeis_a205989
