import Mathlib

/-!
# Can two drums almost sound the same?

Source: https://mathoverflow.net/questions/474950

Question: for a region `D ⊂ ℝ²` let `Λ` be the set of eigenvalues of `-Δ` on `D` with the
Dirichlet boundary condition. Can there be two planar regions `D₁`, `D₂` with eigenvalues `Λ₁`,
`Λ₂` and some `λ > 0` such that `Λ₁ ∩ (λ, ∞) = Λ₂ ∩ (λ, ∞)` but `Λ₁ ≠ Λ₂`, i.e. two regions that
are almost isospectral without being isospectral? `main` states the positive answer.

Conventions:
* A planar region is a nonempty bounded connected open subset of the Euclidean plane.
* Eigenvalues are counted with multiplicity, as in the notion of isospectrality. The Dirichlet
  eigenvalues `λ₀(D) ≤ λ₁(D) ≤ ⋯` of a bounded open set `D` are given by the Courant–Fischer
  min–max principle: `λₖ(D)` is the infimum, over `(k + 1)`-dimensional spaces `V` of smooth
  functions with compact support in `D`, of the maximum over `u ∈ V \ {0}` of the Rayleigh
  quotient `∫ |∇u|² / ∫ u²`. Smooth functions with compact support in `D` are dense in the form
  domain `H¹₀(D)`, so these are the eigenvalues of the Dirichlet Laplacian, each repeated
  according to its multiplicity (indices start at `0`).
* Two such spectra agree above some `λ` without being equal exactly when the eigenvalue
  sequences are different but have the same tail up to a shift of the index:
  `λ_{N₁ + j}(D₁) = λ_{N₂ + j}(D₂)` for all `j`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_474950

open scoped ContDiff
open MeasureTheory

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- A planar region: a nonempty bounded connected open set. -/
def IsRegion (D : Set E2) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D

/-- `u` is a smooth function with compact support contained in `D`. -/
def IsTestFunction (D : Set E2) (u : E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ D

/-- The Rayleigh quotient `∫ |∇u|² / ∫ u²`. -/
noncomputable def rayleigh (u : E2 → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ u x‖ ^ 2) / ∫ x, u x ^ 2

/-- The `k`-th Dirichlet eigenvalue of `D` (from `k = 0`, with multiplicity), by the min–max
principle over finite-dimensional spaces of smooth functions with compact support in `D`. -/
noncomputable def eigenvalue (D : Set E2) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ V : Submodule ℝ (E2 → ℝ), Module.finrank ℝ V = k + 1 ∧
    (∀ u ∈ V, IsTestFunction D u) ∧ r = sSup (rayleigh '' {u | u ∈ V ∧ u ≠ 0})}

theorem main :
    ∃ D₁ D₂ : Set E2, IsRegion D₁ ∧ IsRegion D₂ ∧
      (∃ N₁ N₂ : ℕ, ∀ j : ℕ, eigenvalue D₁ (N₁ + j) = eigenvalue D₂ (N₂ + j)) ∧
      eigenvalue D₁ ≠ eigenvalue D₂ := by
  sorry

end OMA.S_mo_474950
