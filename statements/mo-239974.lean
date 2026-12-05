import Mathlib

/-!
# Nonvanishing of the dual Euler totient on boolean intervals of finite groups

Source: https://mathoverflow.net/questions/239974
Credit: @lightsmite

Question (Sebastien Palcoux, MathOverflow 239974, May 2016). The rank `n` boolean lattice `B_n` is
the subset lattice of `{1, …, n}`. Let `[H, G]` be a boolean interval of finite groups (the interval
of subgroups between `H` and `G` is isomorphic to some `B_n`). Its dual Euler totient is
`φ̂(H, G) := ∑_{K ∈ [H, G]} (-1)^{ℓ(H, K)} |G : K|`, with `ℓ(H, K)` the rank of the boolean lattice
`[H, K]`. "Question: Is the dual Euler totient `φ̂(H, G)` also nonzero?" (The Euler totient
`φ(H, G) = ∑_{K} (-1)^{ℓ(K, G)} |K : H|` is nonzero by Ore's theorem; the author checked the dual
statement for all boolean intervals of index `|G : H| < 32`.) `main` states the affirmative answer.

Formalization notes:
* The interval `[H, G]` is taken inside `G` itself: `Set.Icc H ⊤` in the lattice `Subgroup G`
  (an interval `[H, G']` with `G'` a subgroup of a larger group is the case of the group `G'`).
* "Boolean of rank `n`" is an order isomorphism `e : [H, G] ≃o Finset (Fin n)` (the subset lattice
  of an `n`-element set, ordered by inclusion).
* Under `e`, the interval `[H, K]` is isomorphic to the subset lattice of `e K`, so
  `ℓ(H, K) = (e K).card`; the sum over `K ∈ [H, G]` is written as the sum over `S ⊆ Fin n` of the
  term for `K = e⁻¹ S`. The value does not depend on the choice of `e`.
* `|G : K|` is `Subgroup.index`. For `G = ℤ/6`, `H = 1` (a rank-2 boolean interval) the sum is
  `6 - 3 - 2 + 1 = 2`.
-/

namespace OMA.S_mo_239974

universe u

/-- The dual Euler totient `φ̂(H, G) = ∑_{K ∈ [H, G]} (-1)^{ℓ(H, K)} |G : K|` of a boolean interval
`[H, G]`, computed through an order isomorphism `e : [H, G] ≃o B_n`. -/
noncomputable def dualEulerTotient {G : Type u} [Group G] {H : Subgroup G} {n : ℕ}
    (e : Set.Icc H ⊤ ≃o Finset (Fin n)) : ℤ :=
  ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * ((e.symm S : Subgroup G).index : ℤ)

theorem main : ∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G) (n : ℕ)
    (e : Set.Icc H ⊤ ≃o Finset (Fin n)), dualEulerTotient e ≠ 0 := by
  sorry

end OMA.S_mo_239974
