import Mathlib

/-!
# A289111: a least even value avoiding two shifted powers of two

Source: https://oeis.org/A289111
Credit: @stoyanov-x

OEIS A289111 records the conjecture that `444813635232` is the smallest
nonnegative even number `m` such that, for every `k ≥ 1`, both
`|m - 2^k + 1|` and `|m - 2^k - 1|` are composite.

The absolute values are represented using `Int.natAbs`.  A natural number is
composite exactly when it is greater than one and is not prime; this also
records that neither absolute value may be zero or one.
-/

namespace OMA.S_oeis_a289111

/-- A natural number greater than one and not prime. -/
def Composite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime

/-- The even numbers satisfying the two shifted-power compositeness condition. -/
def goodEven (m : ℕ) : Prop :=
  Even m ∧
    ∀ k : ℕ, 1 ≤ k →
      Composite (Int.natAbs ((m : ℤ) - (2 : ℤ) ^ k + 1)) ∧
      Composite (Int.natAbs ((m : ℤ) - (2 : ℤ) ^ k - 1))

/-- The least-value conjecture recorded in OEIS A289111. -/
theorem main : IsLeast {m : ℕ | goodEven m} 444813635232 := by
  sorry

end OMA.S_oeis_a289111
