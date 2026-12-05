import Mathlib

/-!
Separating the spectrum of a Hermitian matrix via small Gaussian perturbation.
-/

namespace OMA.S_mo_146175

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian →
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ f : ℝ, 0 < f ∧
          1 - ENNReal.ofReal δ ≤
            (MeasureTheory.Measure.pi
              (fun _ : Fin n × Fin n => ProbabilityTheory.gaussianReal 0 1))
              { x : Fin n × Fin n → ℝ | ∃ eigs : Fin n → ℂ,
                  (A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ))).charpoly =
                    ∏ i : Fin n, (Polynomial.X - Polynomial.C (eigs i)) ∧
                  ∀ i j : Fin n, i ≠ j → f ≤ dist (eigs i) (eigs j) } := by
  sorry

end OMA.S_mo_146175
