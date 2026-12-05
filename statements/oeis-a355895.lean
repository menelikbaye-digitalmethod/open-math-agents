import Mathlib

/-!
# OEIS A355895: Even terms of A354790 (they occur at indices 2 and 2^k - 1)

Source: https://oeis.org/A355895
Credit: Sudharsan Rajendiran

A354790 (offset 1): `a(n)` is the least positive squarefree number not already used that is coprime
to the previous `floor(n/2)` terms. A355895 lists the even terms of A354790, divided by 2, in order of
appearance. The entry states that the even terms in A354790 appear at indices
`2, 7, 15, 31, 63, 127, ..., 65535, ...` and conjecturally at indices `2^k - 1` for all `k ≥ 3`.
We state this description of the positions of the even terms: for `n ≥ 1`, `a(n)` is even if and
only if `n = 2` or `n = 2^k - 1` for some `k ≥ 3`.

Conventions: `terms k` lists `a(1), ..., a(k+1)`, newest first; when `a(n)` is chosen the list `l`
of earlier terms has length `n - 1`, so the previous `floor(n/2)` terms are
`l.take ((l.length + 1) / 2)`. An admissible number always exists (a large prime), and the next term
is taken as the `sInf` of the admissible set.
-/

namespace OMA.S_oeis_a355895

/-- The term of A354790 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ Squarefree m ∧ m ∉ l ∧
    ∀ t ∈ l.take ((l.length + 1) / 2), Nat.Coprime m t}

/-- The first `k + 1` terms of A354790, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A354790(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : ∀ n : ℕ, 1 ≤ n → (Even (a n) ↔ (n = 2 ∨ ∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k - 1)) := by
  sorry

end OMA.S_oeis_a355895
