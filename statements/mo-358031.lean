import Mathlib

/-! Source: https://mathoverflow.net/questions/358031 -/

namespace OMA.S_mo_358031

open scoped ContDiff

def MatrixType {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin n → (Fin d → ℝ) → ℝ),
    (∀ i, Continuous (b i) ∧ HasCompactSupport (b i) ∧
      ∀ x, b i x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ x, f x = (NormedSpace.exp (∑ i, b i x • a i)).mulVec x

/-- Density of the proposed family in diffeomorphisms fixing the origin,
with the topology of uniform convergence of each finite jet on compact sets. -/
theorem main : ∀ (d : ℕ) (φ ψ : (Fin d → ℝ) → (Fin d → ℝ)),
    ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
    Function.LeftInverse ψ φ → Function.RightInverse ψ φ → φ 0 = 0 →
    ∀ (K : Set (Fin d → ℝ)), IsCompact K → ∀ (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ f : (Fin d → ℝ) → (Fin d → ℝ), ContDiff ℝ ∞ f ∧ MatrixType f ∧
      ∀ x ∈ K, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j φ x‖ < ε := by sorry

end OMA.S_mo_358031
