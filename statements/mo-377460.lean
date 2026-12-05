import Mathlib

/-! # How much Gleason type theorem do I need? Quasi states vs. states
Source: https://mathoverflow.net/questions/377460

We formalize the automatic-linearity claim for quasi-states on `B(H)`, with
finite-dimensional Hilbert spaces represented in their standard bases by complex
matrices. The assertion is quantified over every Hilbert-space dimension, so a
counterexample in dimension two refutes the unrestricted claim.
-/

namespace OMA.S_mo_377460

open scoped ComplexOrder

theorem main :
    ∀ (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℂ → ℂ),
      (∀ (c : ℂ) A, φ (c • A) = c * φ A) →
      (∀ A, A.PosSemidef → 0 ≤ φ A) →
      (∀ A B, A * B = B * A → φ (A + B) = φ A + φ B) →
      ∃ L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ, ∀ A, L A = φ A := by
  sorry

end OMA.S_mo_377460
