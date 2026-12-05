import Mathlib

/-!
# Can a chain of proper copies cover the Baer–Specker group?

Source: https://mathoverflow.net/questions/182326.

The group is the full countable product of the integers. The family is
linearly ordered by inclusion and each member is an abstract additive copy.
The statement asks for existence without a restriction on the chain's length.
-/

namespace OMA.S_mo_182326

theorem main :
    ∃ C : Set (AddSubgroup (ℕ → ℤ)),
      IsChain (· ≤ ·) C ∧
      (∀ H ∈ C, H ≠ ⊤ ∧ Nonempty (H ≃+ (ℕ → ℤ))) ∧
      ∀ x : ℕ → ℤ, ∃ H ∈ C, x ∈ H := by
  sorry

end OMA.S_mo_182326
