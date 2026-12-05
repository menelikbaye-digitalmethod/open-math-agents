import Mathlib

/-!
# On certain order-automorphisms of the rationals

Source: https://mathoverflow.net/questions/342343
Credit: @chalu72

The question (posed by THC): consider the rationals `ℚ` with the usual order. Let `A` be a subset
of `ℚ` such that, with the induced order, `(A, ≤)` is a dense linear order, and suppose that the
complement of `A` in `ℚ` is not finite. Does there exist an order-automorphism `α` of `(ℚ, ≤)`
such that `A ⊂ α(A) ≠ A`?

`main` is the affirmative answer for every such `A`.

Reading of the source:
* `(A, ≤)` is a dense linear order: between any two elements of `A` there is an element of `A`.
  A dense linear order is taken to have at least two elements (`A.Nontrivial`): for the empty set
  and for a one-point set every automorphism `α` with `A ⊆ α(A)` has `α(A) = A`, so these two
  cases have a trivial negative answer and are not what the question is about. This is the one
  hypothesis that the source does not spell out.
* `A ⊂ α(A) ≠ A` is `A ⊆ α '' A` together with `α '' A ≠ A`.

The page has no accepted answer and its only answer treats a single example. In the comments
YCor guesses that the answer is yes and notes that it is easy when the complement of `A` is dense,
and Alex Kruckman points out that the theorem of Dushnik and Miller (every countably infinite
linear order has a non-trivial endomorphism) does not suffice to handle the complement.
-/

namespace OMA.S_mo_342343

theorem main :
    ∀ A : Set ℚ, A.Nontrivial →
      (∀ a ∈ A, ∀ b ∈ A, a < b → ∃ c ∈ A, a < c ∧ c < b) →
      Aᶜ.Infinite →
      ∃ α : ℚ ≃o ℚ, A ⊆ α '' A ∧ α '' A ≠ A := by
  sorry

end OMA.S_mo_342343
