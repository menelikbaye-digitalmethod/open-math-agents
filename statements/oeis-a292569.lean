import Mathlib

/-!
# OEIS A292569: least pandigital number whose sum with the n-th pandigital number is pandigital

Source: https://oeis.org/A292569
Credit: Sudharsan Rajendiran

A292569(n) is the least pandigital number which sums up with the n-th pandigital number
A171102(n) to another pandigital number, where (as in A171102) a pandigital number contains each
of the digits 0-9 at least once in decimal. The entry notes that a(n) always exists and
conjectures (M. F. Hasler, Sep 2017) that there is always a 10-digit solution, i.e. a(n) < 10^10. Since a(n) is the least
solution, this is equivalent to: for every pandigital `N` there is a pandigital `M < 10^10` with
`N + M` pandigital, which is what we state (avoiding the indexing by A171102).

Conventions: decimal digits via `Nat.digits 10`.
-/

namespace OMA.S_oeis_a292569

/-- `N` is pandigital: every digit `0, ..., 9` occurs in its decimal expansion (A171102). -/
def Pandigital (N : ℕ) : Prop := ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 N

/-- Conjecture (A292569): for every pandigital `N` there is a pandigital `M < 10 ^ 10` such that
`N + M` is pandigital (equivalently, a(n) < 10^10 for all n). -/
theorem main : ∀ N : ℕ, Pandigital N →
    ∃ M : ℕ, M < 10 ^ 10 ∧ Pandigital M ∧ Pandigital (N + M) := by
  sorry

end OMA.S_oeis_a292569
