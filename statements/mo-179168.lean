import Mathlib

/-!
# Is there a hyperplane avoiding two independent sets?

Source: https://mathoverflow.net/questions/179168
Credit: @JeremyDevs

Question (MathOverflow 179168, 2014). Let `V` be a vector space over a field with `5`
elements, and let `A, B ⊆ V` be independent subsets. Must there be a subspace of `V` of
codimension `1` disjoint from `A ∪ B`?

`main` states the expected affirmative answer.

Conventions:
* The field with `5` elements is any finite field `K` with `Fintype.card K = 5`.
* A subspace of codimension `1` is the kernel of a nonzero linear functional `f : V → K`; it is
  disjoint from `A ∪ B` when `f v ≠ 0` for all `v ∈ A ∪ B`.
* `V` is assumed nontrivial (the zero space has no subspace of codimension `1`); no finiteness
  of the dimension is assumed.
-/

namespace OMA.S_mo_179168

/-- For two linearly independent subsets `A, B` of a nonzero vector space over the field with
`5` elements there is a hyperplane disjoint from `A ∪ B`. -/
theorem main : ∀ (K : Type) [Field K] [Fintype K] (V : Type) [AddCommGroup V] [Module K V]
    [Nontrivial V] (A B : Set V), Fintype.card K = 5 →
    LinearIndependent K (fun v : A => (v : V)) → LinearIndependent K (fun v : B => (v : V)) →
    ∃ f : V →ₗ[K] K, f ≠ 0 ∧ ∀ v ∈ A ∪ B, f v ≠ 0 := by
  sorry

end OMA.S_mo_179168
