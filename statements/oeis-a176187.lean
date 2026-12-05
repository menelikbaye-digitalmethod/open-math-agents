import Mathlib

/-!
# OEIS A176187: least eventual period of the iterates of A002326

Source: https://oeis.org/A176187
Credit: Sudharsan Rajendiran

A176187(n) is the least period of the sequence `f(n), f(f(n)), f(f(f(n))), ...`, where
`f = A002326` (the multiplicative order of 2 modulo `2n+1`), after possibly dropping finitely many
initial iterations. The OEIS entry conjectures that for every `n ≥ 0` the sequence of iterates
`f^(m)(n)` is eventually periodic (so that A176187(n) is well defined for all `n`).

Conventions: `f n = orderOf (2 : ZMod (2 * n + 1))`; for `n = 0` this is the order of `2 = 1` in
the trivial ring `ZMod 1`, namely `1`, matching A002326(0) = 1. Since `2n+1` is odd, `2` is a unit
mod `2n+1`, so `f n ≥ 1` always. Eventual periodicity of `m ↦ f^[m] n` is stated as: there exist
`N` and a period `p > 0` with `f^[m + p] n = f^[m] n` for all `m ≥ N`.
-/

namespace OMA.S_oeis_a176187

/-- A002326(n): the multiplicative order of 2 modulo `2n+1`. -/
noncomputable def f (n : ℕ) : ℕ := orderOf (2 : ZMod (2 * n + 1))

theorem main :
    ∀ n : ℕ, ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, f^[m + p] n = f^[m] n := by
  sorry

end OMA.S_oeis_a176187
