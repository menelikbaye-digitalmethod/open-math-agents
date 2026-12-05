import Mathlib

/-!
# OEIS A296615: Lexicographically earliest sequence of distinct positive terms with cube XOR of neighbours

Source: https://oeis.org/A296615
Credit: Sudharsan Rajendiran

A296615 (offset 1): the lexicographically earliest sequence of distinct positive terms such that,
for any `n > 0`, `a(n) XOR a(n+1)` is a cube (bitwise exclusive or). Equivalently, `a(1) = 1` and
`a(n+1)` is the smallest positive integer not already in the sequence such that
`a(n) XOR a(n+1)` is a cube. The OEIS entry conjectures that this sequence is a permutation of the
positive integers.

Conventions: XOR is Lean's bitwise `^^^` on `ℕ`; a cube is `j ^ 3` for some `j : ℕ` (the value `0`
never occurs, since the new term differs from the previous one). The admissible set is always
nonempty (for `j` large, `a(n) XOR j^3` is large and hence unused), and the next term is its
`sInf`. `terms k` lists the first `k + 1` terms, newest first; `a 0 = 0` is a placeholder outside
the offset. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a296615

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ∃ j : ℕ, (l.headD 0) ^^^ m = j ^ 3}

/-- The first `k + 1` terms of A296615, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A296615(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a296615
