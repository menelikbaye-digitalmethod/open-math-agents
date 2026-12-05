import Mathlib
/-! # Fourier transform and Hodge-* operator
https://mathoverflow.net/questions/457847 -/
namespace OMA.S_mo_457847

/-- A basis of the dual lattice in orthonormal plane coordinates. A Fourier mode
indexed by k has ordinary nonnegative Laplacian eigenvalue 4π² |B k|². -/
noncomputable def energy (B : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2 → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * ∑ j, (B.mulVec (fun l => (k l : ℝ)) j) ^ 2

/-- The Hodge star in the oriented orthonormal coframe sends dx to dy and dy to -dx.
Thus dx ± i dy diagonalize it with opposite imaginary eigenvalues. The diagonal
entries of exp(-t Δ*) in the Fourier one-form basis are the following multipliers. -/
noncomputable def starHeat (B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (p : (Fin 2 → ℤ) × Bool) : ℂ :=
  Complex.exp (-(t : ℂ) * (energy B p.1 : ℂ) * (if p.2 then Complex.I else -Complex.I))

/-- Obstruction to the proposed second heat trace: even at positive times its
Fourier diagonal is not absolutely summable, so there is no trace-class heat operator. -/
theorem main : ∀ (B : Matrix (Fin 2) (Fin 2) ℝ), B.det ≠ 0 → ∀ t : ℝ, 0 < t →
  ¬ Summable (fun p => ‖starHeat B t p‖) := by sorry
end OMA.S_mo_457847
