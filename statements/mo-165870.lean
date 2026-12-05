import Mathlib

/-!
# Regularity of polynomial growth of groups

Source: https://mathoverflow.net/questions/165870

Let `G` be a finitely generated group with finite generating set `S`, and let `B_n`
be the size of the ball of radius `n` in the word metric, i.e. the number of elements of
`(S ∪ S⁻¹ ∪ {1})^n`. Polynomial growth of degree `d` means that there are constants
`A, B > 0` with `A n^d ≤ B_n ≤ B n^d` for all `n ≥ 1`.

The question asks whether the ratio `A / B` admits a uniform positive lower bound that
does not depend on the group except possibly through its nilpotent structure or some
other numerical parameters, i.e. whether the sizes of balls are prevented from
oscillating too wildly.

We formalize the most generous version of a positive answer: for every group `G` there is
a positive bound `c (|S|, d)`, which may depend arbitrarily on the group `G` itself (hence
on its nilpotent structure and on any invariant of `G`), on the number `|S|` of generators
and on the degree `d`, such that whenever `S` is a finite generating set of `G` giving
polynomial growth of degree `d`, the constants `A, B` can be chosen with `c (|S|, d) ≤ A / B`.

The only thing that the bound is not allowed to depend on is the particular generating set
beyond its cardinality (otherwise the question is vacuous, as one could take the optimal
constants themselves). The ball of radius `n` is `(insert 1 (S ∪ S⁻¹)) ^ n` as a pointwise
power of sets, and the degree `d` is an arbitrary real number (real power `(n : ℝ) ^ d`).
-/

namespace OMA.S_mo_165870

open Pointwise

/-- The ball of radius `n` in the word metric of `G` with respect to `S`:
the set of products of at most `n` elements of `S ∪ S⁻¹`. -/
def ball {G : Type*} [Group G] (S : Set G) (n : ℕ) : Set G :=
  (insert 1 (S ∪ S⁻¹)) ^ n

/-- The growth function `n ↦ |B_n|` satisfies `A n^d ≤ |B_n| ≤ B n^d` for all `n ≥ 1`. -/
def GrowthBounds {G : Type*} [Group G] (S : Set G) (d A B : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    A * (n : ℝ) ^ d ≤ ((ball S n).ncard : ℝ) ∧ ((ball S n).ncard : ℝ) ≤ B * (n : ℝ) ^ d

theorem main :
    ∀ (G : Type) [Group G], ∃ c : ℕ → ℝ → ℝ, (∀ k d, 0 < c k d) ∧
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
        ∀ d : ℝ, (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ GrowthBounds (S : Set G) d A B) →
          ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ GrowthBounds (S : Set G) d A B ∧
            c S.card d ≤ A / B := by
  sorry

end OMA.S_mo_165870
