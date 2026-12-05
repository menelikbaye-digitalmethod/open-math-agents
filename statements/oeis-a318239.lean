import Mathlib

namespace OMA.S_oeis_a318239

/-- The natural number `k` is the least positive primitive root modulo the prime `p`. -/
def IsLeastPrimitiveRoot (k p : ℕ) : Prop :=
  p.Prime ∧ 0 < k ∧ IsPrimitiveRoot (k : ZMod p) (p - 1) ∧
    ∀ j : ℕ, 0 < j → j < k → ¬ IsPrimitiveRoot (j : ZMod p) (p - 1)

/-- Sequence A318239 records the least-primitive-root values whose first occurrence
is later than the first occurrence of every smaller attainable value.
The initial record for least primitive root 1 is omitted in the source. -/
def IsRecord (k : ℕ) : Prop :=
  1 < k ∧ ∃ p : ℕ, IsLeastPrimitiveRoot k p ∧
    (∀ q < p, ¬ IsLeastPrimitiveRoot k q) ∧
    ∀ j < k, (∃ q, IsLeastPrimitiveRoot j q) → ∃ q < p, IsLeastPrimitiveRoot j q

/-- The three maximum-value conjectures in the comments to OEIS A318239.
Source: https://oeis.org/A318239 -/
theorem main :
    IsGreatest {k : ℕ | IsRecord k ∧ k.Prime} 11 ∧
    IsGreatest {k : ℕ | IsRecord k ∧ Squarefree k} 42 ∧
    IsGreatest {k : ℕ | IsRecord k ∧ Odd k} 45 := by
  sorry

end OMA.S_oeis_a318239
