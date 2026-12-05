import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Unique continuation in a disk

Source: https://mathoverflow.net/questions/393301/unique-continuation-in-a-disk (Ali, 20 May 2021; CC BY-SA 4.0).
Credit: @dzako

Statement: Let `D` be the open unit disc in `ℝ²` centered at the origin. Let `w ∈ C_c^∞(D)` satisfy
`(1 - r²)² Δw + w = 0`. Prove that `w ≡ 0`.

Conventions:
* `ℝ²` is represented by `ℝ × ℝ`, with `r² = x² + y²` and `D = {(x, y) | x² + y² < 1}`.
* `w ∈ C_c^∞(D)` is represented by `ContDiff ℝ ∞ w`, `HasCompactSupport w`, and `tsupport w ⊆ D`.
* `Δw = ∂²w/∂x² + ∂²w/∂y²` is defined via iterated coordinate derivatives (`deriv`).
-/

open scoped ContDiff

namespace OMA.S_mo_393301

/-- The open unit disc in `ℝ²` centered at the origin. -/
def unitDisc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- Partial derivative with respect to the first coordinate `x`. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => f (x, p.2)) p.1

/-- Partial derivative with respect to the second coordinate `y`. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => f (p.1, y)) p.2

/-- The 2D Euclidean Laplacian `Δf = ∂²f/∂x² + ∂²f/∂y²`. -/
noncomputable def laplacian (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX f) p + partialY (partialY f) p

/-- Every `w ∈ C_c^∞(D)` solving `(1 - r²)² Δw + w = 0` on `D` vanishes identically. -/
theorem main :
    ∀ w : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ w →
      HasCompactSupport w →
      tsupport w ⊆ unitDisc →
      (∀ p ∈ unitDisc, (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 * laplacian w p + w p = 0) →
      ∀ p : ℝ × ℝ, w p = 0 := by
  sorry

end OMA.S_mo_393301
