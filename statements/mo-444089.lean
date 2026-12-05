import Mathlib

/-! # Finding an Fq-point on one specific intersection of quadrics
Source: https://mathoverflow.net/questions/444089

The stated uniform search request requires, at a minimum, the following
existence guarantee for sufficiently large characteristic, with no bound
on the number of equations relative to the field size.
-/

namespace OMA.S_mo_444089

theorem main :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Fintype K],
      C < ringChar K → (∃ j : K, j ^ 2 = -1) →
      ∀ (n : ℕ) (a : Fin n → K), Function.Injective a →
        ∃ (y₀ : K) (y : Fin n → K), ∀ i, y i ^ 2 - y₀ ^ 2 = a i := by
  sorry

end OMA.S_mo_444089
