import Mathlib
/-! # Polynomials passing through points with tangential conditions
https://mathoverflow.net/questions/311206

Homogeneous first-order tangency conditions are met in every direction on the
chosen subset by making all first partial derivatives vanish there. The two
box sizes give a bound in terms of the cardinalities of the full set and the
chosen fraction, respectively.
-/
namespace OMA.S_mo_311206
open MvPolynomial

theorem main : ∀ (K : Type*) [Field K] (n : ℕ), 0 < n →
    ∀ (S T : Finset (Fin n → K)), T ⊆ S → ∀ d e : ℕ,
    S.card < (d+1)^n → T.card < (e+1)^n →
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ P.totalDegree ≤ n*(d+e) ∧
      (∀ x ∈ S, eval x P = 0) ∧ (∀ x ∈ T, ∀ i, eval x (pderiv i P) = 0) := by sorry
end OMA.S_mo_311206
