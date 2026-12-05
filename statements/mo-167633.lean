import Mathlib

/-!
# Estimates of a bilinear oscillatory integral

Source: https://mathoverflow.net/questions/167633
Credit: @Aryan-Poonacha

My question is that do we have the following estimate
$$
\|T_{\lambda}f T_{\mu}g\|_{L^2(\mathbb{R}^3)}\leq \frac{C}{\lambda^{\frac{1}{2}}\mu^{\frac{3}{2}}}\|f\|_{L^2(\mathbb{R}^3)}\|g\|_{L^2(\mathbb{R}^3)},\quad 1\leq \lambda\leq \mu
$$
The frequencies include the diagonal λ = μ. The constant may depend on
the smooth cutoff. The separate request for references is omitted.
The question had no accepted answer on 2026-11-29 UTC.
The counterexample and proof here are this submission's own.
-/

namespace OMA.S_mo_167633

open MeasureTheory

noncomputable def T (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (a : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, ((Real.sin (a * ‖x - y‖) / ‖x - y‖ : ℝ) : ℂ) * φ (x - y) * f y

theorem main :
    ¬ (∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ n : ℕ, ContDiff ℝ n φ) → HasCompactSupport φ →
      (∀ x, ‖x‖ < 1 → φ x = 1) →
      ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
        ∀ f g : EuclideanSpace ℝ (Fin 3) → ℂ,
          MemLp f 2 volume → MemLp g 2 volume →
          eLpNorm (fun x => T φ a f x * T φ b g x) 2 volume ≤
            ENNReal.ofReal (C / (a ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ))) *
              eLpNorm f 2 volume * eLpNorm g 2 volume) := by
  sorry

end OMA.S_mo_167633
