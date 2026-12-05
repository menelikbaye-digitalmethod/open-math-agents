import Mathlib

/-!
# m-systems and n-systems in topological rings

Source: https://mathoverflow.net/questions/288072
Credit: @faddat

The question (rings have a multiplicative identity and are not necessarily commutative) defines:
for a ring `R` and `M ⊆ R`, `M` is an m-system iff for every `x, y ∈ M` there is some `f ∈ R`
such that `x f y ∈ M`; and `N ⊆ R` is an n-system iff for every `x ∈ N` there is some `f ∈ R`
such that `x f x ∈ N`. It then asks about the following.

Conjecture: Let `R` be a topological ring, let `N ⊆ R` be an open n-system, and let `f ∈ N`.
Then, there is an open m-system `M` with `f ∈ M ⊆ N`.

(This would generalise Lemma 10.10 of Lam's book on noncommutative rings, which is the case of
the discrete topology; the asker writes that they are beginning to suspect it might not be true.)

Formalisation choices.
* A topological ring is a (unital, not necessarily commutative) `Ring R` with a topology making
  it an `IsTopologicalRing` (addition, negation and multiplication continuous). The ring is not
  assumed to be Hausdorff, as in the question.
* m-systems and n-systems are spelled out exactly as in the definitions above.

The statement below is the conjecture as asked.
-/

namespace OMA.S_mo_288072

/-- In a topological ring, every element of an open n-system `N` lies in an open m-system
contained in `N`. -/
theorem main : ∀ (R : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] (N : Set R),
    IsOpen N → (∀ x ∈ N, ∃ f : R, x * f * x ∈ N) →
    ∀ f ∈ N, ∃ M : Set R, IsOpen M ∧ (∀ x ∈ M, ∀ y ∈ M, ∃ g : R, x * g * y ∈ M) ∧
      f ∈ M ∧ M ⊆ N := by
  sorry

end OMA.S_mo_288072
