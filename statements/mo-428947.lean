import Mathlib

/-!
# Bakry-Emery / LSI for a potential with a jump of V across a sphere

Source: https://mathoverflow.net/questions/428947
-- Credit: @max-otc

The question considers `u(x) = |x|^2 + V(x) 1_{|x| ≥ R}` on `ℝ^d`, with `V ∈ C^2` and
`Hess V ≥ ρ` for every `|x| > R`, and the probability measure `μ = e^{-u} / Z`.
It asks whether a log-Sobolev inequality (LSI) for `μ` on `ℝ^d` can be claimed via
Bakry-Emery.

The claim refuted in the answer (André Schlichting): that the LSI constant can be
chosen depending only on the data `d, R, ρ`, uniformly over all such `V`. His
counterexample is `V^L(x) = |x - L e_1|^2`.

Statement: for all `d ≥ 1`, `R > 0`, `ρ ≥ 0`, there is a constant `C > 0` such that for
every `C^2` function `V` with `Hess V ≥ ρ` on `{|x| > R}`, the measure `μ` satisfies
`Ent_μ(f^2) ≤ 2 C ∫ |∇f|^2 dμ` for all `C^1` compactly supported `f`.

Conventions: `Ent_μ(f^2) = ∫ f^2 log f^2 dμ - (∫ f^2 dμ) log (∫ f^2 dμ)`,
`|∇f| = ‖fderiv ℝ f x‖`, and the Hessian quadratic form is
`fderiv ℝ (fderiv ℝ V) x v v`. The density is `exp (-u x) / ∫ exp (-u)`.
-/

namespace OMA.S_mo_428947

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The potential `u(x) = |x|^2 + V(x) 1_{|x| ≥ R}`. -/
noncomputable def u {d : ℕ} (R : ℝ) (V : E d → ℝ) (x : E d) : ℝ :=
  ‖x‖ ^ 2 + (if R ≤ ‖x‖ then V x else 0)

/-- The normalised density `e^{-u} / Z` with respect to Lebesgue measure. -/
noncomputable def dens {d : ℕ} (R : ℝ) (V : E d → ℝ) (x : E d) : ℝ :=
  Real.exp (-u R V x) / ∫ y : E d, Real.exp (-u R V y)

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ R ρ : ℝ, 0 < R → 0 ≤ ρ →
      ∃ C : ℝ, 0 < C ∧
        ∀ V : E d → ℝ, ContDiff ℝ 2 V →
          (∀ x : E d, R < ‖x‖ → ∀ v : E d,
              ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) →
          ∀ f : E d → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
            (∫ x : E d, f x ^ 2 * Real.log (f x ^ 2) * dens R V x)
              - (∫ x : E d, f x ^ 2 * dens R V x) *
                  Real.log (∫ x : E d, f x ^ 2 * dens R V x)
            ≤ 2 * C * ∫ x : E d, ‖fderiv ℝ f x‖ ^ 2 * dens R V x := by
  sorry

end OMA.S_mo_428947
