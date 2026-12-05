import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polynomial approximation dimensions of Euclidean balls

Source: David Gao, https://mathoverflow.net/questions/503934 (CC BY-SA 4.0).
Euclidean distance is expressed by a sum of coordinate squares. The arbitrary positive slack expresses the infimum over dimension sequences and the upper limit without presuming the infimum is attained.
-/

namespace OMA.S_mo_503934

def admissible (ε : ℝ) (k d : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → 0 < k n ∧ 0 < d n) ∧
  Filter.Tendsto (fun n : ℕ => Real.log (d n) / Real.log n) Filter.atTop (nhds 0) ∧
  ∀ n : ℕ, 0 < n → ∃ P : Fin n → MvPolynomial (Fin (k n)) ℝ,
    (∀ i, (P i).totalDegree ≤ d n) ∧
    ∀ y : Fin n → ℝ, (∑ i, (y i)^2) ≤ 1 → ∃ t : Fin (k n) → ℝ,
      (∑ i, (MvPolynomial.eval t (P i))^2) ≤ 1 ∧
      (∑ i, (y i - MvPolynomial.eval t (P i))^2) ≤ ε^2

theorem main : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ δ : ℝ, 0 < δ → ∃ k d : ℕ → ℕ, admissible ε k d ∧
      ∃ N : ℕ, ∀ n ≥ N, (k n : ℝ) * Real.log n / n ≤ C * |Real.log ε| + δ := by
  sorry

end OMA.S_mo_503934
