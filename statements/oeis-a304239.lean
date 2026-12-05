import Mathlib

/-!
# A304239: Indices where the Mertens function first reaches its extremum between subsequent zeros

Source: https://oeis.org/A304239
-- Credit: @max-otc

Let M(n) = ∑_{k=1}^n μ(k) be the Mertens function (A002321), with M(0) = 0.
A304239 lists the indices n at which M reaches its extremum (maximum of |M|)
between two subsequent zeros a < n < b of M (no zeros strictly between a and b),
for the first time in that interval. Empty intervals between adjacent zeros
are ignored.

Claim: the sequence begins 1, 31, i.e. the 0th and 1st terms (offset 1) are 1 and 31.
-/

namespace OMA.S_oeis_a304239

/-- The Mertens function M(n) = ∑_{k=1}^n μ(k). -/
def mertens (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℤ)

/-- `n` is an index where M first reaches its extremum between two subsequent zeros. -/
def isIndex (n : ℕ) : Prop :=
  ∃ a b : ℕ, a < n ∧ n < b ∧ mertens a = 0 ∧ mertens b = 0 ∧
    (∀ k : ℕ, a < k → k < b → mertens k ≠ 0) ∧
    (∀ k : ℕ, a < k → k < b → |mertens k| ≤ |mertens n|) ∧
    (∀ k : ℕ, a < k → k < n → |mertens k| < |mertens n|)

theorem main : Nat.nth isIndex 0 = 1 ∧ Nat.nth isIndex 1 = 31 := by
  sorry

end OMA.S_oeis_a304239
