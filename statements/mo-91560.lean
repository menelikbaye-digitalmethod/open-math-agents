import Mathlib

/-! # Growth of the recurrence coefficients of orthogonal polynomials

Source: https://mathoverflow.net/questions/91560

The claimed bulk estimate includes the existence of the orthonormal polynomials
needed for the recurrence. Only the finitely many degrees necessary to state each
recurrence are required here; no existence at arbitrarily high degree for a fixed
`N` is imposed.
-/
namespace OMA.S_mo_91560
open Filter MeasureTheory Polynomial

noncomputable def OrthonormalThrough (V : ℝ → ℝ) (N m : ℕ) (P : ℕ → ℝ[X]) : Prop :=
  (∀ i ≤ m, (P i).natDegree = i) ∧
  ∀ i ≤ m, ∀ j ≤ m,
    Integrable (fun x => (P i).eval x * (P j).eval x * Real.exp (-(N : ℝ) * V x)) ∧
    (∫ x, (P i).eval x * (P j).eval x * Real.exp (-(N : ℝ) * V x)) =
      if i = j then 1 else 0

theorem main :
    ∀ V : ℝ → ℝ, Continuous V →
      Tendsto (fun x => V x - 2 * Real.log |x|) (comap abs atTop) atTop →
      ∃ ε M : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
        ∃ (P : ℕ → ℝ[X]) (a b : ℕ → ℝ),
          ∀ k : ℕ, |(k : ℝ) / N - 1| ≤ ε →
            OrthonormalThrough V N (k + 1) P ∧
            X * P k = C (a (k + 1)) * P (k + 1) + C (b k) * P k + C (a k) * P (k - 1) ∧
            |a k| ≤ M ∧ |b k| ≤ M := by
  sorry

end OMA.S_mo_91560
