import Mathlib

/-!
# OEIS A355896: positions of the multiples of 3 in A354790

Source: https://oeis.org/A355896
Credit: Sudharsan Rajendiran

A355896 lists the multiples of 3 in A354790, divided by 3, in order of appearance. A354790(n)
is the least positive squarefree number not already used that is coprime to the previous
`floor(n/2)` terms (offset 1, `a(1) = 1`). The entry notes that the multiples of 3 in A354790
appear at indices `3, 7, 17, 35, 71, 143, ...` and conjectures that they appear at indices
`9 * 2^k - 1` for all `k ≥ 1`. We state: the set of indices `n ≥ 1` with `3 ∣ A354790(n)` is
exactly `{3, 7} ∪ {9 * 2^k - 1 : k ≥ 1}`.

Conventions: `terms k` is the list of the first `k` terms of A354790 in order; the next term,
of index `n = k + 1`, is the least `m > 0` that is squarefree, not in the list, and coprime to the
last `floor(n/2)` listed terms (such `m` always exists: take a large prime).
-/

namespace OMA.S_oeis_a355896

/-- The next term of A354790 after the list `L` of previous terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ Squarefree m ∧ m ∉ L ∧
    ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime m x}

/-- The first `k` terms of A354790. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A354790(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main :
    {n : ℕ | 1 ≤ n ∧ 3 ∣ a n} = {3, 7} ∪ {n | ∃ k : ℕ, 1 ≤ k ∧ n = 9 * 2 ^ k - 1} := by
  sorry

end OMA.S_oeis_a355896
