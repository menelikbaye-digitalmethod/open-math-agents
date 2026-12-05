import Mathlib

/-!
# Polynomial primitives in one dimension

Source: https://mathoverflow.net/questions/427816

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Every polynomial over a characteristic-zero field is the derivative of a
polynomial. This is the one-dimensional polynomial de Rham case mentioned
in the question; it does not prove the general polynomial-to-smooth transfer.
-/
namespace OMA.S_mo_427816

theorem main : ∀ {K : Type*} [Field K] [CharZero K] (p : Polynomial K),
    ∃ q : Polynomial K, q.derivative = p := by
  sorry
end OMA.S_mo_427816
