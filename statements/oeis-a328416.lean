import Mathlib

/-!
# OEIS A328416: smallest k such that (Z/mZ)* = C_2 X C_(2k) has exactly n solutions m

Source: https://oeis.org/A328416
Credit: Sudharsan Rajendiran

A328412(k) is the number of positive integers `m` with `(Z/mZ)* ≅ C_2 X C_(2k)`, and A328416(n) is
the smallest `k` for which there are exactly `n` such `m`, or 0 if no such `k` exists. The OEIS
entry (Jianing Song) conjectures that `a(n) > 0` for all `n ≥ 0`, that is, every number occurs in
A328412. We state: for every `n ≥ 0` there is `k ≥ 1` such that exactly `n` positive integers `m`
satisfy `(Z/mZ)* ≅ C_2 X C_(2k)`.

Conventions: `C_2 X C_(2k)` is `Multiplicative (ZMod 2 × ZMod (2k))`, and the isomorphism is a
`MulEquiv` with the unit group `(ZMod m)ˣ`. The set of such `m` is finite (its elements have
`phi(m) = 4k`), so `Set.ncard` is its cardinality.
-/

namespace OMA.S_oeis_a328416

/-- The number of `m ≥ 1` with `(Z/mZ)* ≅ C_2 X C_(2k)` (A328412(k)). -/
noncomputable def numSol (k : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * k)))}

theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ numSol k = n := by
  sorry

end OMA.S_oeis_a328416
