import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Prime

/-!
# Restricted extension of prime ideals of the polynomial ring over Q

Source: https://mathoverflow.net/questions/301500

Let `R = ℚ[x₁, ..., xₙ]` be the multivariate polynomial ring in `n` indeterminates over `ℚ`, and
let `V = span_ℚ {x₁, ..., xₙ}` be the `ℚ`-linear subspace of `R` spanned by the indeterminates.
Given a prime ideal `p ◁ R` such that `p ∩ V = {0}`, the question asks whether there always exists
a maximal ideal `m ◁ R` containing `p` such that `m ∩ V = {0}`.
-/

namespace OMA.S_mo_301500

/-- The `ℚ`-linear subspace of `ℚ[x₁, ..., xₙ]` spanned by the indeterminates `x₁, ..., xₙ`. -/
noncomputable def linearSpan (n : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) :=
  Submodule.span ℚ (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℚ))

/-- Every prime ideal `p` of `ℚ[x₁, ..., xₙ]` intersecting `span_ℚ {x₁, ..., xₙ}` trivially
extends to a maximal ideal `m` intersecting `span_ℚ {x₁, ..., xₙ}` trivially. -/
theorem main :
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℚ)),
      p.IsPrime →
      (∀ f ∈ p, f ∈ linearSpan n → f = 0) →
      ∃ m : Ideal (MvPolynomial (Fin n) ℚ),
        m.IsMaximal ∧ p ≤ m ∧ (∀ f ∈ m, f ∈ linearSpan n → f = 0) := by
  sorry

end OMA.S_mo_301500
