import Mathlib

/-!
# OEIS A304122: squarefree numbers of the form 2^k + 5^m

Source: https://oeis.org/A304122
Credit: Sudharsan Rajendiran

A304122 lists the squarefree numbers of the form `2^k + 5^m`, where `k` is a positive integer and
`m` is a nonnegative integer: 3, 5, 7, 13, 17, 21, ... The entry records that Zhi-Wei Sun's
conjecture in A304081 has the following equivalent version: any even number greater than 4 can be
written as the sum of a prime and a term of this sequence, and any odd number greater than 8 can be
written as the sum of a prime and twice a term of this sequence. We state this version.

Conventions: `InSeq t` means `t` is squarefree and `t = 2^k + 5^m` with `k ≥ 1`, `m ≥ 0`.
-/

namespace OMA.S_oeis_a304122

/-- `t` is a term of A304122. -/
def InSeq (t : ℕ) : Prop := Squarefree t ∧ ∃ k m : ℕ, 1 ≤ k ∧ t = 2 ^ k + 5 ^ m

theorem main :
    (∀ n : ℕ, Even n → 4 < n → ∃ p t : ℕ, p.Prime ∧ InSeq t ∧ n = p + t) ∧
    (∀ n : ℕ, Odd n → 8 < n → ∃ p t : ℕ, p.Prime ∧ InSeq t ∧ n = p + 2 * t) := by
  sorry

end OMA.S_oeis_a304122
