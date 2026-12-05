import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Problem: mo-409232 — When are nodal lines on a sphere geodesics?
Source: https://mathoverflow.net/questions/409232
LeftToSolve: https://lefttosolve.com/p/mo-409232

Let `(S², g)` be a Riemannian sphere and `L := Δ_{S²} + q` a Schrödinger operator on `S²`.
Suppose that `L` has Morse index equal to one and that `u ∈ C^∞(S²)` (`u ≠ 0`) lies in
the kernel of `L`. Must the nodal set `C = {x ∈ S² : u(x) = 0}` be a closed geodesic of `(S², g)`?

We formalize the affirmative claim for the standard round unit sphere `S² ⊂ ℝ³`
(where closed geodesics are precisely the great circles `{p ∈ S² : ⟨n, p⟩ = 0}` for `n ≠ 0`).
The spherical gradient squared `|∇_{S²} u|²` and spherical Laplacian `Δ_{S²} u` on `S²`
are defined intrinsically via the degree-0 radial extension `radialExt u (p) = u (p / ‖p‖)`.
-/

namespace OMA.S_mo_409232

open scoped ContDiff

/-- The unit sphere `S² ⊂ ℝ³`. -/
def S2 : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- Degree-0 homogeneous radial extension `p ↦ u(p / ‖p‖)`. -/
noncomputable def radialExt (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let r := Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
  u (p.1 / r, p.2.1 / r, p.2.2 / r)

/-- Partial derivatives in `ℝ³`. -/
noncomputable def dx (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => f (x, p.2.1, p.2.2)) p.1

noncomputable def dy (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f (p.1, y, p.2.2)) p.2.1

noncomputable def dz (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun z : ℝ => f (p.1, p.2.1, z)) p.2.2

/-- Intrinsic squared tangential gradient `|∇_{S²} u|²` on `S²`. -/
noncomputable def sphereGradSq (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let v := radialExt u
  (dx v p) ^ 2 + (dy v p) ^ 2 + (dz v p) ^ 2

/-- Intrinsic Laplace–Beltrami operator `Δ_{S²} u` on the round unit sphere `S²`. -/
noncomputable def sphereLaplacian (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let v := radialExt u
  dx (dx v) p + dy (dy v) p + dz (dz v) p

/-- Standard spherical-coordinate parametrization of `S²`. -/
noncomputable def sphereParam (θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)

/-- Surface integral `∫_{S²} f dA` on the round unit sphere `S²`. -/
noncomputable def sphereIntegral (f : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    Real.sin θ * ∫ φ in (-Real.pi)..Real.pi, f (sphereParam θ φ)

/-- The index quadratic form `Q_q(v) = ∫_{S²} (|∇_{S²} v|² - q v²) dA` of `L = Δ_{S²} + q`. -/
noncomputable def indexForm (q v : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  sphereIntegral (fun p => sphereGradSq v p - q p * (v p) ^ 2)

/-- `L = Δ_{S²} + q` has Morse index equal to 1: the index form `Q_q` is negative on some
smooth function `v₀`, and no 2-dimensional subspace of `C^∞(S²)` is negative definite for `Q_q`. -/
def HasMorseIndexOne (q : ℝ × ℝ × ℝ → ℝ) : Prop :=
  (∃ v₀ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ v₀ ∧ indexForm q v₀ < 0) ∧
  (∀ v₁ v₂ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ v₁ → ContDiff ℝ ∞ v₂ →
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ indexForm q (fun p => a * v₁ p + b * v₂ p))

/-- A closed geodesic of the round unit sphere `S²` is a great circle. -/
def IsGreatCircle (C : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∃ n : ℝ × ℝ × ℝ, n ≠ (0, 0, 0) ∧
    C = {p ∈ S2 | n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2 = 0}

theorem main :
    ∀ (q u : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ q →
      ContDiff ℝ ∞ u →
      (∃ p ∈ S2, u p ≠ 0) →
      (∀ p ∈ S2, sphereLaplacian u p + q p * u p = 0) →
      HasMorseIndexOne q →
      IsGreatCircle {p ∈ S2 | u p = 0} := by
  sorry

end OMA.S_mo_409232
