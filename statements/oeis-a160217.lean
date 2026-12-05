import Mathlib

/-!
# OEIS A160217: Minimal increasing sequence with a(1) = 3 respecting membership in A003159

Source: https://oeis.org/A160217
Credit: Sudharsan Rajendiran

A160217 (offset 1, Vladimir Shevelev, May 04 2009) is the minimal increasing sequence with
`a(1) = 3` such that, for every `n`, `a(n)` and `n` are both in or both not in A003159, the numbers
whose binary expansion ends in an even number of zeros. The entry conjectures: let `m > 3` belong to
A003159 and let `b(n)` be the minimal increasing sequence with `b(1) = m` and the same property;
then `a(n) = b(n)` for all `n` larger than some `m`-dependent index.

Conventions: membership of a positive integer `k` in A003159 is `Even (padicValNat 2 k)`.
For a start value `m`, the sequence `seq m` is indexed from `1` (`seq m 0` is an unused
placeholder): `seq m 1 = m` and `seq m (n + 1)` is the least `k > seq m n` with
`k ∈ A003159 ↔ n + 1 ∈ A003159` (taken as `sInf` of the set of such `k`, which is nonempty).
A160217 is `seq 3`.
-/

namespace OMA.S_oeis_a160217

/-- Membership in A003159: the binary expansion of `k` ends in an even number of zeros. -/
def inA (k : ℕ) : Prop := Even (padicValNat 2 k)

/-- The minimal increasing sequence with first term `m` (at index 1) such that the `n`-th term and
`n` are both in or both not in A003159. Index `0` is a placeholder equal to `0`. -/
noncomputable def seq (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => m
  | n + 2 => sInf {k : ℕ | seq m (n + 1) < k ∧ (inA k ↔ inA (n + 2))}

/-- A160217(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := seq 3 n

theorem main :
    ∀ m : ℕ, 3 < m → inA m → ∃ N : ℕ, ∀ n : ℕ, N < n → seq m n = a n := by
  sorry

end OMA.S_oeis_a160217
