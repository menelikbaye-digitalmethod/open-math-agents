import Mathlib

/-!
# OEIS A328417: numbers k at which A328412 sets a new record

Source: https://oeis.org/A328417
Credit: Sudharsan Rajendiran

A328417 lists the numbers `k` such that A328412(k) sets a new record, i.e. such that
`(Z/mZ)* = C_2 X C_(2k)` has more solutions `m` than for all `k' < k`. Here A328412(n) is the number of solutions `m` to `(Z/mZ)* = C_2 X C_(2n)`, where
`(Z/mZ)*` is the multiplicative group of integers modulo `m`. The entry conjectures that this
sequence is infinite, that is to say, A328412 is unbounded. We state this conjecture.

Conventions: `c n` is the number of `m` with a group isomorphism
`(ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n))` (the set is finite since
`phi(m) = 4n`; `m = 0` never qualifies since `(ZMod 0)ˣ = ℤˣ` has order 2). For `n ≥ 1`,
the record set is `{k ≥ 1 | ∀ j, 1 ≤ j < k → c j < c k}`; the conjecture is that it is infinite.
-/

namespace OMA.S_oeis_a328417

/-- A328412(n): the number of `m` with `(Z/mZ)* ≅ C_2 × C_(2n)`. -/
noncomputable def c (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}

theorem main : Set.Infinite {k : ℕ | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → c j < c k} := by
  sorry

end OMA.S_oeis_a328417
