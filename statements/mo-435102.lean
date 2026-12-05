import Mathlib

/-!
# Canonicity in split sequence in cotangent spaces

Source: https://mathoverflow.net/questions/435102

In the local algebra of third-order jets, the substitution x ↦ x + x²
fixes the cotangent quotient. It moves every lift of the cotangent class
of x. Thus a section cannot be natural under all local algebra
automorphisms, even for this local algebra over the rationals.
-/

namespace OMA.S_mo_435102

open Polynomial

abbrev Jet := AdjoinRoot ((X : ℚ[X]) ^ 3)
noncomputable def x : Jet := AdjoinRoot.root ((X : ℚ[X]) ^ 3)

theorem main :
    ∃ σ : Jet ≃ₐ[ℚ] Jet,
      σ x = x + x ^ 2 ∧
      (∀ z : Jet, x ^ 2 * σ z = x ^ 2 * z) ∧
      ∀ y : Jet, y - x ∈ (Ideal.span {x}) ^ 2 → σ y ≠ y := by
  sorry

end OMA.S_mo_435102
