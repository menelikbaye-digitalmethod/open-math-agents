import Mathlib

/-!
# Nagel's conjecture on frequent elements in union-closed families

Source: https://arxiv.org/abs/2412.03863
(Further analysis on the second frequency of union-closed set families), Conjecture 1
Credit: @faddat

From the paper. A union-closed set family F is a set family satisfying: A, B in F
implies A union B in F. Nagel conjectured:

Conjecture 1. For any union-closed set family F with ground set of size at least k,
there are k elements, each of which lies in at least |F| / (2^(k-1) + 1) many sets in F.

For k = 1 this is the Union-Closed Sets Conjecture. The abstract reports that the
conjecture is known for k >= 3, and for k = 2 when |F| is outside a particular range.

The ground set is taken to be the union of the members of F. Families are finite
families of finite sets of natural numbers, which loses no generality.
-/

namespace OMA.S_arxiv_2412_03863

/-- Nagel's conjecture: in a union-closed family whose ground set has at least `k ≥ 1`
elements, there are `k` elements each lying in at least `|F| / (2 ^ (k - 1) + 1)` of
the sets of the family. -/
theorem main : ∀ (k : ℕ) (F : Finset (Finset ℕ)), 0 < k →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    k ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F.card ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card := by
  sorry

end OMA.S_arxiv_2412_03863
