import Mathlib

/-!
# Are all solutions of the heat equation with zero initial data continuous at `t = 0`?

Source: https://mathoverflow.net/questions/476915

Question: let `u ∈ C⁰([0,T], 𝒟'(ℝⁿ))` be a distributional solution of the heat equation
`∂ₜu - Δu = 0` on `(0,T] × ℝⁿ` with zero initial data, i.e. `⟨u(t), φ⟩ → 0` as `t → 0` for every
test function `φ`. By hypoellipticity `u` is smooth on `(0,T) × ℝⁿ`, and such solutions need not
vanish (Tychonoff). Is every such solution continuous up to `t = 0`, i.e. does `u`, extended by
`u(0, ·) = 0`, lie in `C⁰([0,T) × ℝⁿ)`? `main` states the positive answer.

Conventions:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` and `Δ` is the sum of the pure second partial derivatives
  along the standard basis vectors.
* Distributional solutions on `(0,T) × ℝⁿ` are exactly the smooth classical solutions, so `u`
  is a function that is smooth on `(0,T) × ℝⁿ` and solves the heat equation there; the initial
  condition is `∫ u(t,x) φ(x) dx → 0` as `t → 0⁺` for every smooth compactly supported `φ`.
  Continuity of `t ↦ u(t)` in `𝒟'(ℝⁿ)` for `t > 0` is automatic.
* The extension by `0` is continuous on `[0,T) × ℝⁿ` exactly when `u(t,x) → 0` as
  `(t,x) → (0,x₀)` with `t > 0`, for every `x₀ ∈ ℝⁿ`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_476915

open scoped ContDiff Topology
open Filter MeasureTheory

/-- The Laplacian of `f : ℝⁿ → ℝ` at `x`: the sum of the pure second partial derivatives along
the standard basis vectors. -/
noncomputable def laplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
    (EuclideanSpace.single i (1 : ℝ))

theorem main :
    ∀ (n : ℕ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), 0 < T →
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
        (Set.Ioo 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        deriv (fun s => u s x) t = laplacian (u t) x) →
      (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun t => ∫ x, u t x * φ x) (𝓝[>] 0) (𝓝 0)) →
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
          (𝓝[Set.Ioi 0 ×ˢ Set.univ] (0, x₀)) (𝓝 0) := by
  sorry

end OMA.S_mo_476915
