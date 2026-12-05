import Mathlib

/-!
# Spectral radius of a unit-circle Kac–Murdock–Szegő matrix

Source: https://mathoverflow.net/questions/334626

For a fixed nonreal phase of unit modulus, what is the growth of the largest
eigenvalue in modulus? We state the second-order asymptotic for the spectral
radius. It implies that the leading equivalent is N / log N, independently
of the fixed phase. The finite-dimensional complex spectrum uses the usual
matrix eigenvalues.
-/

namespace OMA.S_mo_334626

def kms (N : ℕ) (ρ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ρ ^ Nat.dist i.val j.val

noncomputable def radius (N : ℕ) (ρ : ℂ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ (kms N ρ))

theorem main : ∀ ρ : ℂ, ‖ρ‖ = 1 → ρ ≠ 1 → ρ ≠ -1 →
    Filter.Tendsto (fun N : ℕ => (N:ℝ) / radius N ρ - Real.log N + Real.log (Real.log N))
      Filter.atTop (nhds (Real.log ‖1 - ρ^2‖)) := by
  sorry

end OMA.S_mo_334626
