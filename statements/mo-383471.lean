import Mathlib

namespace OMA.S_mo_383471

/-- Title: Can you define inductive data types over categories other than Set?
Source: https://mathoverflow.net/questions/383471

The initial algebra for the monoid endofunctor `M ↦ M ⨿ FreeMonoid Unit` is
represented by the free monoid on `ℕ`, with the successor action on generators
and generator `0` as the distinguished constant. -/
theorem main :
    ∀ (M : Type) (_ : Monoid M) (s : M →* M) (a : M),
      ∃! h : FreeMonoid ℕ →* M,
        h (FreeMonoid.of 0) = a ∧
        ∀ n : ℕ, h (FreeMonoid.of (n + 1)) = s (h (FreeMonoid.of n)) := by
  sorry

end OMA.S_mo_383471
