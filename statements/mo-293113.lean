import Mathlib

/-!
# Number of orthogonal operators in representations of the Unitary Group

Source: https://mathoverflow.net/questions/293113
Credit: @zarnab222-dev

The source considers operators E_{i,alpha} = rho(g_alpha) e_i rho(g_alpha)^dagger, where e_i is the diagonal
matrix unit at position i, and observes: for SU(2) with D = 2J+1, the minimal N giving D^2 linearly
independent operators E_{i,alpha} is N = 4J+1. This states the case J = 1/2 (rho the defining representation
of SU(2), D = 2, so the claim is N = 3): for every N <= 2 and every choice of g_1, ..., g_N in SU(2) the span
of the operators E_{i,alpha} has dimension less than 4, and for some g_1, g_2, g_3 in SU(2) it has dimension 4,
the whole of the 2 x 2 complex matrices. The dagger is the conjugate transpose (star).
-/

namespace OMA.S_mo_293113

/-- SU(2) as the special unitary group of 2 x 2 complex matrices. -/
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The diagonal matrix unit e_i. -/
def E (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i i 1

/-- The operators E_{i,alpha} = g_alpha e_i g_alpha^dagger for i = 1, 2 and alpha = 1, ..., N. -/
def ops {N : ℕ} (g : Fin N → SU2) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  Set.range fun p : Fin 2 × Fin N => (g p.2 : Matrix (Fin 2) (Fin 2) ℂ) * E p.1 * star (g p.2 : Matrix (Fin 2) (Fin 2) ℂ)

theorem main :
    (∀ N : ℕ, N ≤ 2 → ∀ g : Fin N → SU2, Module.finrank ℂ (Submodule.span ℂ (ops g)) < 4) ∧
    (∃ g : Fin 3 → SU2, Module.finrank ℂ (Submodule.span ℂ (ops g)) = 4) := by
  sorry

end OMA.S_mo_293113
