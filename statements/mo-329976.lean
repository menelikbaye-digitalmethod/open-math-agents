import Mathlib

/-!
# Do rational radicals determine a Galois automorphism up to conjugacy?

Source: https://mathoverflow.net/questions/329976
Credit: @saphitv

We use the algebraic numbers in ℂ as an algebraic closure of ℚ. All choices of
a positive-degree root of a rational are included. The exception for complex
conjugation is expressed up to conjugacy, so it is independent of the chosen
complex embedding.
-/

namespace OMA.S_mo_329976

abbrev Qbar := ↥(algebraicClosure ℚ ℂ)
abbrev G := Qbar ≃ₐ[ℚ] Qbar

/-- Complex conjugation on the algebraic numbers. -/
noncomputable def complexConjugation : G :=
  letI : IsAlgClosure ℚ Qbar := algebraicClosure.isAlgClosure ℚ ℂ
  (Complex.conjAe.restrictScalars ℚ).restrictNormal Qbar

/-- A root of a rational number, with any choice of root. -/
def IsRadical (x : Qbar) : Prop :=
  ∃ (n : ℕ) (q : ℚ), 0 < n ∧ x ^ n = algebraMap ℚ Qbar q

/-- Every automorphism agreeing with `σ` on rational radicals is conjugate to `σ`. -/
def Determined (σ : G) : Prop :=
  ∀ τ : G, (∀ x : Qbar, IsRadical x → τ x = σ x) → IsConj τ σ

/-- The negative answer proposed in the question. -/
theorem main : ∀ σ : G, Determined σ → σ = 1 ∨ IsConj σ complexConjugation := by
  sorry

end OMA.S_mo_329976
