import Mathlib

/-!
# MathOverflow 193757: Automorphisms of k((X))

Source: https://mathoverflow.net/questions/193757
Credit: @YevhenDiachenko0

The asker wants a reference for the fact: if `k` is a perfect field of characteristic `p` and
`K = k((X))`, then every `k`-linear automorphism of `K` is continuous for the usual (X-adic)
valuation on `K`. We state exactly this fact. `K` is Mathlib's `LaurentSeries k` with the topology
of its `Valued` instance (the X-adic valuation `LaurentSeries.valued`). A `k`-linear automorphism of
the field `K` is a ring automorphism of `K` commuting with the `k`-scalars, i.e. an element of
`LaurentSeries k ≃ₐ[k] LaurentSeries k`. The characteristic is a prime `p` (`CharP k p`).
-/

universe u

namespace OMA.S_mo_193757

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectField k]
    (σ : LaurentSeries k ≃ₐ[k] LaurentSeries k), Continuous σ := by
  sorry

end OMA.S_mo_193757
