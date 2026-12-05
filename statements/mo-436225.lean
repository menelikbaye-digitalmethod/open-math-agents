import Mathlib

/-! Source: https://mathoverflow.net/questions/436225 -/

namespace OMA.S_mo_436225

open MvPolynomial
open scoped BigOperators

/-- The derivation module of the polynomial domain in n indeterminates. -/
abbrev Derivations (k : Type*) [Field k] (n : ℕ) :=
  Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)

/-- The Euler derivation for the grading assigning variable i weight w i. -/
noncomputable def euler {k : Type*} [Field k] {n : ℕ} (w : Fin n → ℕ) : Derivations k n :=
  ∑ i, (w i • (X i : MvPolynomial (Fin n) k)) • pderiv i

/-- In every positively weighted polynomial domain over a characteristic-zero field, the coordinate derivations form a basis and the Euler derivation is outside this minimal generating family. -/
theorem main : ∀ (k : Type*) [Field k] [CharZero k] (n : ℕ) (w : Fin n → ℕ),
  2 ≤ n → (∀ i, 0 < w i) →
  ∃ b : Module.Basis (Fin n) (MvPolynomial (Fin n) k) (Derivations k n),
    (∀ i, b i = pderiv i) ∧ euler w ∉ Set.range b ∧
    ∀ (m : Fin n →₀ ℕ) (r : k),
      euler w (monomial m r) = (∑ i, w i * m i) • monomial m r := by sorry

end OMA.S_mo_436225
