import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Getting an a priori energy estimate from PDE weak formulation

Source: https://mathoverflow.net/questions/235667/getting-an-a-priori-energy-estimate-from-pde-weak-formulation
(ATagIsAKeyword, 6 April 2016; CC BY-SA 4.0).
Credit: @dzako

Question: On a bounded domain `Ω`, suppose `u, v` satisfy the coupled energy inequalities
  `(d/dt) ∫_Ω u² + c₁ ∫_Ω |∇u|² + n ∫_Ω u² ≤ n ∫_Ω u v`
  `(d/dt) ∫_Ω v² + c₂ ∫_Ω |∇v|² ≤ (c₁ / 2) ∫_Ω |∇u|²`
for constants `c₁, c₂ > 0` independent of `n`, with `u(0), v(0) ∈ L^∞(Ω)` and the spatial mean
value of `v(t)` over `Ω` constant in time `t`. Can one obtain a uniform bound on `u` and/or `v`
in `L²(0, T; L²(Ω))` independent of `n`?

Conventions:
* We state the question on the bounded 1D domain `Ω = (0, 1)` for classical smooth (`C^∞`)
  functions `u, v : ℝ × ℝ → ℝ` (with fixed smooth initial data `u₀, v₀ ∈ L^∞(0, 1)` — making the
  hypotheses even stronger, so a disproof rules out any uniform bound even for smooth functions
  with fixed smooth initial data!).
* `main` states the affirmative answer: for every `T, c₁, c₂ > 0` and every fixed smooth initial
  data `u₀, v₀ : ℝ → ℝ`, there exists a uniform constant `M` (independent of `n`) such that every
  smooth pair `(u, v)` satisfying the two differential inequalities on `[0, T]` with initial data
  `u(0, ·) = u₀`, `v(0, ·) = v₀` and constant mean `∫_0^1 v(t, x) dx` satisfies either
  `∫_0^T ∫_0^1 u(t, x)² dx dt ≤ M` or `∫_0^T ∫_0^1 v(t, x)² dx dt ≤ M`.
-/

namespace OMA.S_mo_235667

open scoped ContDiff

/-- A smooth pair `(u, v)` satisfies the coupled energy inequalities on `[0, T] × [0, 1]` with
parameters `(c₁, c₂, n)`, initial data `(u₀, v₀)`, and constant spatial mean of `v`. -/
def SatisfiesEnergySystem (T c₁ c₂ : ℝ) (n : ℕ) (u₀ v₀ : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry u) ∧
  ContDiff ℝ ∞ (Function.uncurry v) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, (∫ x in (0 : ℝ)..1, v t x) = ∫ x in (0 : ℝ)..1, v 0 x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    deriv (fun s => ∫ x in (0 : ℝ)..1, (u s x) ^ 2) t +
      c₁ * (∫ x in (0 : ℝ)..1, (deriv (u t) x) ^ 2) +
      (n : ℝ) * (∫ x in (0 : ℝ)..1, (u t x) ^ 2) ≤
      (n : ℝ) * (∫ x in (0 : ℝ)..1, u t x * v t x)) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    deriv (fun s => ∫ x in (0 : ℝ)..1, (v s x) ^ 2) t +
      c₂ * (∫ x in (0 : ℝ)..1, (deriv (v t) x) ^ 2) ≤
      (c₁ / 2) * (∫ x in (0 : ℝ)..1, (deriv (u t) x) ^ 2))

/-- Uniform `L²(0, T; L²(0, 1))` a priori bound independent of `n` for either `u` or `v`. -/
theorem main :
    ∀ (T c₁ c₂ : ℝ), 0 < T → 0 < c₁ → 0 < c₂ →
    ∀ (u₀ v₀ : ℝ → ℝ), ContDiff ℝ ∞ u₀ → ContDiff ℝ ∞ v₀ →
      ∃ M : ℝ, ∀ (n : ℕ) (u v : ℝ → ℝ → ℝ),
        SatisfiesEnergySystem T c₁ c₂ n u₀ v₀ u v →
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (u t x) ^ 2) ≤ M ∨
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (v t x) ^ 2) ≤ M := by
  sorry

end OMA.S_mo_235667
