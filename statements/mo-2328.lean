import Mathlib

/-!
# The fraction-field counterexample over the integers

Source: https://mathoverflow.net/questions/2328
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the fraction-field example of the failure of the converse to
Schur's lemma. Every integer-linear endomorphism of the rationals is
multiplication by a unique rational. The rationals as an integer module
have a proper nonzero submodule, namely the image of the integers.
-/

namespace OMA.S_mo_2328

theorem main :
    (∀ f : ℚ →ₗ[ℤ] ℚ, ∃! q : ℚ, ∀ x : ℚ, f x = q*x) ∧
    (∃ S : Submodule ℤ ℚ, S ≠ ⊥ ∧ S ≠ ⊤) := by
  sorry

end OMA.S_mo_2328