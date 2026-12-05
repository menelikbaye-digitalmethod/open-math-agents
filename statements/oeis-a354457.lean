import Mathlib

/-!
# OEIS A354457: least common product of two disjoint n-sets of positive integers

Source: https://oeis.org/A354457
Credit: Sudharsan Rajendiran

A354457(n) is the least integer for which there exist two disjoint sets of `n` positive integers each
(all `2n` integers distinct) such that the product of the integers in either set is `a(n)`. For
`n ≥ 2`, Jon E. Schoenfield (May 12 2024) lets `b(n)` be the square root of the smallest square that can
be expressed as the product of `2n` distinct positive integers, notes `a(n) ≥ b(n)`, and conjectures
`a(n) = b(n)` for every `n ≥ 2`. We state this conjecture.

Conventions: sets are `Finset ℕ` not containing `0`; products are `Finset.prod id`. `a n` and `b n`
are defined with `sInf` over `ℕ`.
-/

namespace OMA.S_oeis_a354457

/-- A354457(n): the least `m` that is the product of each of two disjoint `n`-element sets of
positive integers. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S T : Finset ℕ, 0 ∉ S ∧ 0 ∉ T ∧ Disjoint S T ∧ S.card = n ∧ T.card = n ∧
    S.prod id = m ∧ T.prod id = m}

/-- `b n`: the square root of the smallest square that is the product of `2n` distinct positive
integers. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = m ^ 2}

theorem main : ∀ n : ℕ, 2 ≤ n → a n = b n := by
  sorry

end OMA.S_oeis_a354457
