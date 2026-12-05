import Mathlib

/-!
Warion and Torrésani, https://arxiv.org/abs/2306.14550, ask whether their
adaptive transforms admit inversion from the coefficients alone. We give the
negative answer for their time-focused transform (Section 2, equations 7–10).
Even a window equal to one near the origin and a focus bounded by eight
can identify two different signals, for every allowed frequency relabeling.
The collision below is pointwise in both parameters, hence also holds in L².
-/

namespace OMA.S_arxiv_2306_14550

open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

/-- A finite partition into continuous pieces, allowing either endpoint convention. -/
inductive Pieces : (ℝ → ℝ) → Prop where
  | continuous {f} : Continuous f → Pieces f
  | cut {f g} (a v : ℝ) : Pieces f → Pieces g →
      Pieces (fun t => if t < a then f t else if t = a then v else g t)

def AdmissibleFocus (σ : Signal → ℝ → ℝ) : Prop :=
  (∀ f t, 1 ≤ σ f t) ∧
  (∀ f a b, ∃ u, Pieces u ∧ Set.EqOn (σ f) u (Icc a b)) ∧
  (∀ f, Tendsto (σ f) atBot (𝓝 1) ∧ Tendsto (σ f) atTop (𝓝 1)) ∧
  ∀ f, ∃ u : ℕ → Signal, (∀ n, ∃ g : ℝ → ℂ,
    u n =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g) ∧
    Tendsto u atTop (𝓝 f) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t, |σ (u n) t - σ f t| < ε

noncomputable def coefficients (γ : ℝ → ℝ) (h : ℝ → ℂ)
    (σ : Signal → ℝ → ℝ) (f : Signal) (t freq : ℝ) : ℂ :=
  ∫ x : ℝ, f x * star ((Real.sqrt (deriv γ freq) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * γ freq * x) *
    (Real.sqrt (σ f t) : ℂ) * h (σ f t * (x-t)))

theorem main : ∀ (γ : ℝ ≃o ℝ), ContDiff ℝ 1 γ → ContDiff ℝ 1 γ.symm →
    (∀ x, γ (-x) = -γ x) → ∃ (h : ℝ → ℂ) (σ : Signal → ℝ → ℝ),
    Continuous h ∧ HasCompactSupport h ∧ h 0 = 1 ∧ AdmissibleFocus σ ∧
    (∀ f t, σ f t ≤ 8) ∧ ¬ Function.Injective (coefficients γ h σ) := by
  sorry

end OMA.S_arxiv_2306_14550
