import Mathlib

/-!
# A351928: Powers of two with only ternary digits `0` and `1` (Erdős).

Source: https://oeis.org/A351928
Name: `a(n)` is the smallest positive integer `k` such that `2^k` has no digit
`2` among the last `n` digits of its ternary expansion (with `2^k >= 3^(n-1)`).
The entry records Erdős's (~1978) conjecture about the global condition:

Conjecture: `1`, `4`, and `256` are the only powers of two whose ternary
expansion consists solely of `0`s and `1`s.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

A direct search confirms that for `0 <= k <= 1200` the ternary expansion of
`2^k` uses only `0` and `1` exactly when `k` is `0`, `2`, or `8`.  The body
stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a351928

/-- `powTwoTernaryLE1 k` says that the ternary expansion of `2^k` uses only the
digits `0` and `1`. -/
def powTwoTernaryLE1 (k : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 3 (2 ^ k), d ≤ 1

/-- Erdős's conjecture: the only powers of two with ternary digits `0`/`1`
are `1 = 2^0`, `4 = 2^2` and `256 = 2^8`. -/
theorem main :
    ∀ k : ℕ, powTwoTernaryLE1 k → 2 ^ k = 1 ∨ 2 ^ k = 4 ∨ 2 ^ k = 256 := by
  sorry

end OMA.S_oeis_a351928
