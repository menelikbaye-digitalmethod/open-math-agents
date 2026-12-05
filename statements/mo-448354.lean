import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card

/-!
# Number of spatial critical points of a solution to the heat equation in higher dimensions

Source: https://mathoverflow.net/questions/448354/number-of-spatial-critical-points-of-a-solution-to-the-heat-equation-in-higher-d
(posed by thachung, 7 June 2023; CC BY-SA 4.0).
Credit: @dzako

Question: Can the number of spatial critical points of a solution to the heat equation
  `∂_t u = Δ u`, `u(θ, 0) = u₀(θ)`
on the `n`-sphere `S^n` (`n ≥ 2`) increase as time advances?

Conventions:
* `S^n` is modeled as the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`.
* Any function `f : S^n → ℝ` extends radially (0-homogeneously) to `ℝ^{n+1} \ {0}` via
  `radialExt f q = f (‖q‖⁻¹ • q)`.
* At `p ∈ S^n`, the intrinsic Riemannian gradient of `f` vanishes iff `fderiv ℝ (radialExt f) p = 0`,
  and the Laplace–Beltrami operator `Δ_{S^n} f(p)` equals the Euclidean Laplacian
  `Δ_{ℝ^{n+1}} (radialExt f)(p)` (since radial derivatives of a 0-homogeneous extension vanish).
* `main` states the affirmative answer ("yes, for some `n ≥ 2` and classical solution `u` to the
  heat equation on `S^n`, there is a time `t₁ > 0` at which the number of spatial critical points
  is strictly greater than at `t = 0`").
-/

namespace OMA.S_mo_448354

/-- The unit `n`-sphere `S^n ⊂ ℝ^{n+1}`. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The 0-homogeneous radial extension of a function `f : S^n → ℝ` to `ℝ^{n+1}` (set to `0` at
the origin). -/
noncomputable def radialExt {n : ℕ} (f : Sphere n → ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if h : q = 0 then 0
  else f ⟨‖q‖⁻¹ • q, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (norm_pos_iff.2 h)), inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The Laplace–Beltrami operator `Δ_{S^n} f(p)` computed extrinsically as the Euclidean Laplacian
of the 0-homogeneous radial extension `radialExt f` at `p ∈ S^n`. -/
noncomputable def sphereLaplacian {n : ℕ} (f : Sphere n → ℝ) (p : Sphere n) : ℝ :=
  ∑ i : Fin (n + 1),
    fderiv ℝ (fun y => fderiv ℝ (radialExt f) y (EuclideanSpace.single i (1 : ℝ)))
      (p : EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace.single i (1 : ℝ))

/-- The set of spatial critical points of `f : S^n → ℝ`. -/
def criticalPoints {n : ℕ} (f : Sphere n → ℝ) : Set (Sphere n) :=
  {p : Sphere n | fderiv ℝ (radialExt f) (p : EuclideanSpace ℝ (Fin (n + 1))) = 0}

/-- In dimension `n ≥ 2`, there exists a classical solution `u` to the heat equation
`∂_t u = Δ_{S^n} u` on `S^n × [0, ∞)` whose number of spatial critical points strictly increases
between `t = 0` and some `t₁ > 0`. -/
theorem main :
    ∃ (n : ℕ), 2 ≤ n ∧
    ∃ (u : ℝ → Sphere n → ℝ),
      (∀ t : ℝ, 0 ≤ t → ContDiffOn ℝ 2 (radialExt (u t)) {(0 : EuclideanSpace ℝ (Fin (n + 1)))}ᶜ) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ p : Sphere n,
        HasDerivAt (fun s => u s p) (sphereLaplacian (u t) p) t) ∧
      ∃ t₁ : ℝ, 0 < t₁ ∧
        (criticalPoints (u t₁)).Finite ∧
        (criticalPoints (u 0)).encard < (criticalPoints (u t₁)).encard := by
  sorry

end OMA.S_mo_448354
