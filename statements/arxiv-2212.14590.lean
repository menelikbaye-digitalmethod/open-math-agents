import Mathlib

/-!
# Characteristic speeds of the isothermal plasma flux

Louis Reboul, Marc Massot, and Alejandro Alvarez Laguna,
*Numerical challenges in the simulation of 1D bounded low-temperature plasmas
with charge separation in various collisional regimes*,
the flux Jacobian eigenvalue calculation following equation (5).
https://arxiv.org/abs/2212.14590

The flux in conserved variables (density, momentum) is (m, m²/n + nc²).
At positive density n and positive sound speed c, its real Jacobian
eigenvalues are u + c and u − c, where u = m/n.
-/

namespace OMA.S_arxiv_2212_14590

open scoped Matrix

noncomputable def flux (c : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, w.2 ^ 2 / w.1 + w.1 * c ^ 2)

noncomputable def fluxJacobian (c n m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun ρ => (flux c (ρ, m)).1) n, deriv (fun j => (flux c (n, j)).1) m;
     deriv (fun ρ => (flux c (ρ, m)).2) n, deriv (fun j => (flux c (n, j)).2) m]

theorem main : ∀ (c n m : ℝ) (_hc : 0 < c) (_hn : 0 < n) (eigenvalue : ℝ),
    eigenvalue ∈ spectrum ℝ (fluxJacobian c n m) ↔ eigenvalue = m / n + c ∨ eigenvalue = m / n - c := by
  sorry

end OMA.S_arxiv_2212_14590
