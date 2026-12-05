import Mathlib

/-! Source: https://mathoverflow.net/questions/387043 -/

namespace OMA.S_mo_387043

open Matrix
open scoped Matrix.Norms.L2Operator
open NormedSpace

/-- The spectral overlap of the two generators determines whether the
symmetric exponential splitting is uniformly bounded on the positive
time axis. A pair of eigenvalues matters precisely when their respective
eigenvectors have nonzero overlap. -/
theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ ≤ C) ↔
      ∀ i j, ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j ≠ 0 →
        hA.eigenvalues i + hB.eigenvalues j ≤ 0 := by sorry

end OMA.S_mo_387043
