import Mathlib

/-! Source: https://mathoverflow.net/questions/39466 -/

namespace OMA.S_mo_39466

open MvPolynomial
open scoped BigOperators

noncomputable def equation {n k : ℕ} (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ)
    (j : Fin k) : MvPolynomial (Option (Fin n)) ℂ :=
  ∑ i, C (c j i) * X (some i) ^ a j

noncomputable def systemIdeal {n k : ℕ} (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ)
    (torus : Bool) (s : Finset (Fin n)) (u : Fin n → ℂ) :
    Ideal (MvPolynomial (Option (Fin n)) ℂ) :=
  Ideal.span (Set.range (equation a c) ∪
    ((fun i => X (some i) - C (u i)) '' (↑s : Set (Fin n))) ∪
    if torus then {X none * (∏ i : Fin n, X (some i)) - 1} else ∅)

/-- A polynomial ideal membership test decides whether any partial assignment extends to an affine or torus solution of the unmixed homogeneous system. -/
theorem main : ∀ (n k : ℕ) (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ)
    (torus : Bool) (s : Finset (Fin n)) (u : Fin n → ℂ),
  (∃ x : Fin n → ℂ, (∀ i ∈ s, x i = u i) ∧
    (∀ j : Fin k, ∑ i, c j i * x i ^ a j = 0) ∧
    (torus = true → ∀ i, x i ≠ 0)) ↔ systemIdeal a c torus s u ≠ ⊤ := by sorry

end OMA.S_mo_39466
