import Mathlib

/-!
# OEIS A276495: the smallest de Polignac number n with n + 2^k always composite

Source: https://oeis.org/A276495
Credit: Sudharsan Rajendiran

A276495 lists the odd numbers not of the form `p + 2^m` (`p` prime, `m ≥ 0`), i.e. de Polignac
numbers, at which the least `k` with `n + 2^k` prime (A067760) sets a new record. The entry
(Arkadiusz Wesolowski, Sep 2016) remarks that there exist de Polignac numbers `n` such that
`n + 2^k` is composite for all `k ≥ 1`, and that it is conjectured that 30666137 is the smallest
such number. We state this conjecture.

Conventions: a de Polignac number is an odd `n` with `n ≠ p + 2^m` for every prime `p` and every
`m : ℕ`. The claim is `IsLeast` of the set of de Polignac numbers `n` such that `n + 2^k` is not
prime for every `k ≥ 1`; this includes that 30666137 itself is such a number. Checked numerically:
30666137 is a de Polignac number and `30666137 + 2^k` is composite for `1 ≤ k < 1500`.
-/

namespace OMA.S_oeis_a276495

/-- `n` is a de Polignac number: odd and not of the form `p + 2^m` with `p` prime, `m ≥ 0`. -/
def IsDePolignac (n : ℕ) : Prop := Odd n ∧ ∀ p m : ℕ, p.Prime → n ≠ p + 2 ^ m

/-- The conjecture: 30666137 is the smallest de Polignac number `n` such that `n + 2^k` is
composite for all `k ≥ 1`. -/
theorem main :
    IsLeast {n : ℕ | IsDePolignac n ∧ ∀ k : ℕ, 1 ≤ k → ¬ (n + 2 ^ k).Prime} 30666137 := by
  sorry

end OMA.S_oeis_a276495
