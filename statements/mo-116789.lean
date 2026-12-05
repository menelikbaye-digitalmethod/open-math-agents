import Mathlib

/-!
# A generalization of the SET problem

Source: https://mathoverflow.net/questions/116789
Credit: @bry789123-star

The post defines f(n,d) as the least positive integer such that every collection
of f(n,d) d-tuples of integers contains n whose average is an integer d-tuple,
and recalls the theorem of Erdos, Ginzburg and Ziv: f(n,1) = 2n - 1.
Stated here: for every positive integer n, the least positive m such that every
collection (multiset) of m 1-tuples of integers contains n of them whose
average is an integer tuple is exactly 2n - 1.
The post's own question, about a generalisation of f, is open-ended and is not stated here.
-/

namespace OMA.S_mo_116789

/-- `Forces n d m`: every collection (multiset) of `m` `d`-tuples of integers contains
`n` of them whose average is an integer `d`-tuple, i.e. `n` divides every coordinate
of their sum. -/
def Forces (n d m : ℕ) : Prop :=
  ∀ s : Multiset (Fin d → ℤ), Multiset.card s = m →
    ∃ t ≤ s, Multiset.card t = n ∧ ∀ i, (n : ℤ) ∣ t.sum i

theorem main : ∀ n : ℕ, 0 < n → IsLeast {m : ℕ | 0 < m ∧ Forces n 1 m} (2 * n - 1) := by
  sorry

end OMA.S_mo_116789
