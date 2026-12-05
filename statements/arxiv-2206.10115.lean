import Mathlib

namespace OMA.S_arxiv_2206_10115

/-- A nonzero element has filtration degree `i` if level `i` is the first level
containing it. -/
def HasDegree {R : Type*} [Ring R] (F : ℕ → AddSubgroup R) (a : R) (i : ℕ) : Prop :=
  a ≠ 0 ∧ a ∈ F i ∧ ∀ j < i, a ∉ F j

/-- Proposition 3.2 of Jason P. Bell, Ken Brown, Zahra Nazemian, and Daniel Smertnig,
*On noncommutative bounded factorization domains and prime rings*
(https://arxiv.org/abs/2206.10115). An exhaustive filtered ring whose nonzero
degree-zero elements are units and whose associated graded ring is a domain
is a bounded factorization domain. The graded-domain hypothesis is expressed by
the paper's equivalent nonvanishing condition on the products of leading terms. -/
theorem main :
    ∀ (R : Type*) [Ring R] [Nontrivial R] (F : ℕ → AddSubgroup R),
      Monotone F → (∀ a : R, ∃ i : ℕ, a ∈ F i) →
      (∀ (a : R), a ≠ 0 → a ∈ F 0 → IsUnit a) →
      (∀ (a b : R) (i j : ℕ), HasDegree F a i → HasDegree F b j →
        HasDegree F (a * b) (i + j)) →
      (∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) ∧
      (∀ a : R, a ≠ 0 →
        (¬ IsUnit a → ∃ xs : List R, (∀ x ∈ xs, Irreducible x) ∧ xs.prod = a) ∧
        ∃ bound : ℕ, ∀ xs : List R, (∀ x ∈ xs, Irreducible x) → xs.prod = a →
          xs.length ≤ bound) := by
  sorry

end OMA.S_arxiv_2206_10115
