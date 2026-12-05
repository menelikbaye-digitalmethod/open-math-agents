import Mathlib

/-!
# OEIS A328412: number of m with (Z/mZ)* = C_2 X C_(2n)

Source: https://oeis.org/A328412
Credit: Sudharsan Rajendiran

A328412(n) (offset 1) is the number of solutions `m` to `(Z/mZ)* = C_2 X C_(2n)`, where `(Z/mZ)*`
is the multiplicative group of integers modulo `m`: 2, 4, 4, 1, 3, 7, 0, ... The entry states two
conjectures:
1. every number occurs in this sequence (A328416(n) > 0 for every `n`);
2. this sequence is unbounded (A328417 and A328418 are infinite).
We state both, as a conjunction.

Conventions: `c n` is the number of `m` with a group isomorphism
`(ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n))` (the set is finite since `phi(m) = 4n`;
`m = 0` never qualifies since `(ZMod 0)ˣ = ℤˣ` has order 2). In 1, every natural number, including
`0`, occurs as `c n` for some `n ≥ 1` (A328416 is indexed from 0).
-/

namespace OMA.S_oeis_a328412

/-- A328412(n): the number of `m` with `(Z/mZ)* ≅ C_2 × C_(2n)`. -/
noncomputable def c (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}

theorem main :
    (∀ v : ℕ, ∃ n : ℕ, 1 ≤ n ∧ c n = v) ∧ (∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < c n) := by
  sorry

end OMA.S_oeis_a328412
