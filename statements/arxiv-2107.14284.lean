import Mathlib

/-!
# The supernorm is a monoid isomorphism from partitions to the positive integers

Source: https://arxiv.org/abs/2107.14284 (Madeline Locus Dawsey, Matthew Just and Robert
Schneider, A supernormal partition statistic), Proposition 1.1.

The abstract ends with conjectured Abelian-type formulas built from a table of supernormal
correspondences. This file formalizes only Proposition 1.1, which the paper proves.

Setting. A partition is a finite multiset of positive integers (its parts); the empty partition
is allowed. Partition multiplication `λ · λ'` is concatenation, i.e. multiset union, written
`λ + λ'` for multisets, with the empty partition as identity. With `p_i` the `i`-th prime
(`p_1 = 2`), the supernorm is `N̂(λ) = p_{λ_1} p_{λ_2} ⋯ p_{λ_r}`, with `N̂(∅) = 1`.

Proposition 1.1: the supernorm map `N̂ : P → ℕ` is an isomorphism between the monoid `(P, ·)`
and the monoid `(ℕ, ·)` of positive integers under multiplication. Here the codomain is `ℕ+`, and
the isomorphism is stated as: `N̂` is bijective, `N̂(∅) = 1` and `N̂(λ · λ') = N̂(λ) N̂(λ')`.
The `i`-th prime is `Nat.nth Nat.Prime (i - 1)` (Mathlib indexes primes from `0`).
-/

namespace OMA.S_arxiv_2107_14284

/-- The `i`-th prime `p_i` (`p_1 = 2`), as a positive integer. -/
noncomputable def ithPrime (i : ℕ+) : ℕ+ :=
  ⟨Nat.nth Nat.Prime ((i : ℕ) - 1), (Nat.prime_nth_prime _).pos⟩

/-- The supernorm `N̂(λ)`: the product of `p_{λ_j}` over the parts of `λ`. -/
noncomputable def supernorm (l : Multiset ℕ+) : ℕ+ :=
  (l.map ithPrime).prod

/-- Proposition 1.1. -/
theorem main :
    Function.Bijective supernorm ∧ supernorm 0 = 1 ∧
      ∀ l₁ l₂ : Multiset ℕ+, supernorm (l₁ + l₂) = supernorm l₁ * supernorm l₂ := by
  sorry

end OMA.S_arxiv_2107_14284
