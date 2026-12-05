import Mathlib

/-!
# OEIS A328418: records in A328412

Source: https://oeis.org/A328418
Credit: Sudharsan Rajendiran

A328418 lists the records in A328412. Here A328412(n) is the number of solutions `m` to `(Z/mZ)* = C_2 X C_(2n)`, where
`(Z/mZ)*` is the multiplicative group of integers modulo `m`. The entry conjectures that this
sequence is infinite, that is to say, A328412 is unbounded. We state this conjecture.

Conventions: `c n` is the number of `m` with a group isomorphism
`(ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n))` (the set is finite since
`phi(m) = 4n`; `m = 0` never qualifies since `(ZMod 0)ˣ = ℤˣ` has order 2). For `n ≥ 1`,
the record values form an infinite sequence iff `c` is unbounded, which is how we state the conjecture.
-/

namespace OMA.S_oeis_a328418

/-- A328412(n): the number of `m` with `(Z/mZ)* ≅ C_2 × C_(2n)`. -/
noncomputable def c (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}

theorem main : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < c n := by
  sorry

end OMA.S_oeis_a328418
