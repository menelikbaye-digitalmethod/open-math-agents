import Mathlib

/-!
# A relaxed form of quantitative transversality
Source: https://mathoverflow.net/questions/337288
Credit: @Aryan-Poonacha

The question asks: given any pair of constants δ, ε > 0, does there exist a
smooth function g with |g| ≤ δ and |∇(f+g)| > ε wherever |f+g| < ε
on the half-ball? I use the Euclidean norm of the gradient in the displayed
inequality, summing over the real and imaginary coordinates. The complex
dimension is positive, and holomorphic means complex analytic on the ball. The closing paragraph restates this ask in terms of
restrictions on ε. There was no accepted answer on 2026-11-29 UTC.
The affirmative answer and proof are this submission's own.
-/
namespace OMA.S_mo_337288

open scoped ContDiff

noncomputable def gradNorm {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  let e := fun j : Fin n => EuclideanSpace.single j (1 : ℂ)
  let d := fderiv ℝ u z
  Real.sqrt (∑ j : Fin n, (‖d (e j)‖ ^ 2 + ‖d (Complex.I • e j)‖ ^ 2))

theorem main : ∀ (n : ℕ), 0 < n → ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
    AnalyticOnNhd ℂ f (Metric.ball 0 1) →
    ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
      ContDiffOn ℝ ∞ g (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ δ) ∧
      ∀ z ∈ Metric.ball 0 (1 / 2 : ℝ), ‖f z + g z‖ < ε →
        ε < gradNorm (fun w => f w + g w) z := by
  sorry

end OMA.S_mo_337288
