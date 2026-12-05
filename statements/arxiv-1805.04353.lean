import Mathlib

namespace OMA.S_arxiv_1805_04353

open scoped BigOperators

/-- Squared Euclidean norm `x₁² + x₂² + x₃² + x₄²` of an integer vector in `ℤ⁴`. -/
def normSq (v : Fin 4 → ℤ) : ℤ := ∑ i, v i ^ 2

/-- The standard inner product `⟨v|w⟩` on `ℤ⁴`. -/
def dot (v w : Fin 4 → ℤ) : ℤ := ∑ i, v i * w i

/-- A `p`-orthonormal system in `ℤ⁴` (Lacalle–Gatti): a set of vectors of norm `p`
that are pairwise orthogonal. With four vectors it is a `p`-orthonormal base. -/
def IsPOrthonormal (p : ℤ) (S : Finset (Fin 4 → ℤ)) : Prop :=
  (∀ v ∈ S, normSq v = p) ∧ ∀ v ∈ S, ∀ w ∈ S, v ≠ w → dot v w = 0

/-- Lacalle and Gatti, Extended Lagrange's four-square theorem (arXiv:1805.04353),
Conjecture 4.1: given an integer `p ≥ 1` and a nonempty `p`-orthonormal system `S`
in `ℤ⁴`, `S` can be extended to a `p`-orthonormal base, i.e. a `p`-orthonormal
system of four vectors containing `S`. -/
theorem main :
    ∀ (p : ℤ), 1 ≤ p → ∀ S : Finset (Fin 4 → ℤ), S.Nonempty → IsPOrthonormal p S →
      ∃ B : Finset (Fin 4 → ℤ), S ⊆ B ∧ B.card = 4 ∧ IsPOrthonormal p B := by
  sorry

end OMA.S_arxiv_1805_04353
