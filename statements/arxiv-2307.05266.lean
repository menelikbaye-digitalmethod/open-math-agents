import Mathlib

/-!
# Boundary origin of non-unit pressure Schur eigenvalues in the staggered Stokes scheme

Source: https://arxiv.org/abs/2307.05266
Credit: @marcusbuffett

The conjecture in Section 1 concerns the nonzero spectrum of the pressure Schur
complement in equations (3) and (4). The constant-pressure null mode is excluded.
In the compatible staggered stencil, `B` is the negative divergence and `C`
is the curl. The discrete curl of the pressure gradient vanishes. The positive
velocity Laplacian is the sum of the divergence and curl energies and a wall
penalty. Each entry of `wall` is the square root of the corresponding diagonal
penalty from the tangential no-slip stencil (zero at unaffected velocity nodes).
The staggered matrix decomposition also appears in arXiv:2309.01255, equations
(16)–(18).

An eigenpair for the Schur complement is expressed by solving the velocity
equation and applying `B` to its solution. This formulation allows a
pseudoinverse when the velocity Laplacian has a nullspace.
-/

open Matrix
open scoped Matrix

namespace OMA.S_arxiv_2307_05266

/-- Velocity Laplacian assembled from the divergence, curl and tangential
wall terms. -/
noncomputable def velocityLaplacian {P V Q : Type} [Fintype P] [Fintype V] [Fintype Q]
    [DecidableEq V] (B : Matrix P V ℝ) (C : Matrix Q V ℝ) (wall : V → ℝ) : Matrix V V ℝ :=
  Bᵀ * B + Cᵀ * C + (diagonal wall)ᵀ * diagonal wall

/-- The nonzero pressure Schur modes differ from unit modes exactly when their
velocity solve activates the no-slip penalty. In particular with no no-slip
nodes every nonzero pressure Schur eigenvalue is one. -/
theorem main :
    ∀ {P V Q : Type} [Fintype P] [Fintype V] [Fintype Q] [DecidableEq V],
    ∀ (B : Matrix P V ℝ) (C : Matrix Q V ℝ) (wall : V → ℝ),
    B * Cᵀ = 0 →
    ∀ (p : P → ℝ) (u : V → ℝ) (eigenvalue : ℝ),
    p ≠ 0 → eigenvalue ≠ 0 →
    velocityLaplacian B C wall *ᵥ u = Bᵀ *ᵥ p →
    B *ᵥ u = eigenvalue • p →
    (eigenvalue = 1 ↔ diagonal wall *ᵥ u = 0) := by sorry

end OMA.S_arxiv_2307_05266
