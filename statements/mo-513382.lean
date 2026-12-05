import Mathlib

/-!
# Is the inscribed-disc ratio `R_3` monotone under curve-shortening flow?

Source: https://mathoverflow.net/questions/513382
-- Credit: @max-otc

The question asks whether the "circularness" measures `R_i` satisfy property 1': `R(C)` is
nondecreasing under curve-shortening flow `∂C/∂t = κ n`. The claim refuted by the answer
(a potential counterexample for non-convex curves) is the one for
`R_3(C) = max_{D disc, D ⊆ I(C)} A(D) / A(I(C))`.

Conventions:
* Curves are smooth, immersed, embedded, 1-periodic parametrisations `γ t : ℝ → ℝ²`
  (`EuclideanSpace ℝ (Fin 2)`), with `γ` smooth in `(t, u)` for `t ∈ (0, T)`.
* The flow is `∂_t γ = κ n = |γ_u|⁻¹ ∂_u (γ_u / |γ_u|)`.
* `I(C)` is the closed region: the curve together with the bounded component(s) of its complement.
* `R_3` is the supremum of `π r² / A(I(C))` over closed discs of radius `r` contained in `I(C)`.
* Property 1' (nondecreasing) is stated for all `0 < s ≤ t < T`.
-/

namespace OMA.S_mo_513382

open MeasureTheory

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The closed region bounded by a Jordan curve with image `S`: `S` together with the
bounded components of its complement. -/
def region (S : Set E) : Set E :=
  S ∪ {x | x ∈ Sᶜ ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

/-- `R_3(C) = max_{D disc, D ⊆ I(C)} A(D) / A(I(C))`, as a supremum. -/
noncomputable def R3 (S : Set E) : ℝ :=
  sSup {x : ℝ | ∃ (c : E) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r ⊆ region S ∧
    x = Real.pi * r ^ 2 / (volume (region S)).toReal}

theorem main :
    ∀ (T : ℝ) (γ : ℝ → ℝ → E),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry γ) (Set.Ioo 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Ioo 0 T, ∀ u, γ t (u + 1) = γ t u) →
      (∀ t ∈ Set.Ioo 0 T, Set.InjOn (γ t) (Set.Ico 0 1)) →
      (∀ t ∈ Set.Ioo 0 T, ∀ u, deriv (γ t) u ≠ 0) →
      (∀ t ∈ Set.Ioo 0 T, ∀ u,
        deriv (fun s => γ s u) t =
          (‖deriv (γ t) u‖)⁻¹ •
            deriv (fun v => (‖deriv (γ t) v‖)⁻¹ • deriv (γ t) v) u) →
      ∀ s ∈ Set.Ioo 0 T, ∀ t ∈ Set.Ioo 0 T, s ≤ t →
        R3 (Set.range (γ s)) ≤ R3 (Set.range (γ t)) := by
  sorry

end OMA.S_mo_513382
