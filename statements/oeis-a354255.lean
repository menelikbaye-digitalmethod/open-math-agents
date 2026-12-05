import Mathlib

/-!
# OEIS A354255: Even numbers in A090252 in order of appearance

Source: https://oeis.org/A354255
Credit: Sudharsan Rajendiran

A090252 (the Two-Up sequence, offset 1) is defined by: `b(n)` is the least positive number not
already used that is coprime to the previous `floor(n/2)` terms. A354255 lists its even terms.
N. J. A. Sloane conjectured (May 22 2022) that the indices of the even numbers in A090252 are
precisely the numbers A083329(m) = `3 * 2^(m-1) - 1`, `m ≥ 1`, i.e. `2, 5, 11, 23, 47, ...`.

Conventions: `terms k` is the list `[b(1), ..., b(k)]` in index order, built greedily; `b n` is the
`n`-th entry (offset 1). The conjecture is stated as: for every `n ≥ 1`, `b n` is even iff
`n = 3 * 2^(m-1) - 1` for some `m ≥ 1`.
-/

namespace OMA.S_oeis_a354255

/-- The next term after the prefix `L = [b(1), ..., b(k)]`: the least positive number not in `L`
coprime to the last `floor((k+1)/2)` entries of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime m x}

/-- `terms k = [b(1), ..., b(k)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A090252(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → (Even (b n) ↔ ∃ m : ℕ, 1 ≤ m ∧ n = 3 * 2 ^ (m - 1) - 1) := by
  sorry

end OMA.S_oeis_a354255
