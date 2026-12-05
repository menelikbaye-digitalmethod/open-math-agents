import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Finding an "optimal" quotient in a free group

Source: https://mathoverflow.net/questions/234939 (2016).
Credit: @yhay81

For a finite set `A ⊆ ℤⁿ ∖ {0}`, the question calls a subgroup `H` with `A ∩ H = ∅` optimal if
its index is minimal, and asks for an algorithm polynomial in `n` and `|A|`. A comment (Jim Belk)
notes that "the index of `H` can be arbitrarily large even in the case where `n = 1` and
`|A| = 1` (e.g. if `A = {k!}`)", so the size of the elements of `A` must enter the complexity.

That remark is stated here: for every `N` there is a nonzero integer `m` (namely `m = N!`) such
that every finite-index subgroup `H` of `ℤ` with `m ∉ H` has index greater than `N`.

Not stated here: the algorithmic questions, the nonabelian case, and the answers' bounds.
-/

namespace OMA.S_mo_234939

/-- Avoiding a single nonzero integer can force an arbitrarily large index. -/
theorem main :
    ∀ N : ℕ, ∃ m : ℤ, m ≠ 0 ∧
      ∀ H : AddSubgroup ℤ, H.FiniteIndex → m ∉ H → N < H.index := by
  sorry

end OMA.S_mo_234939
