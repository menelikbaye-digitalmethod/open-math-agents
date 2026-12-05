import Mathlib

/-!
# MathOverflow 234848: Sequence of subharmonic functions on shrinking domains

Source: https://mathoverflow.net/questions/234848
Credit: @YevhenDiachenko0

Let `G_η = {(x, y) : -η < x < η, 0 < y < 1}`. The question: if `u_η ≥ 0` is a sequence of subharmonic
functions on `G_η` with `∫_{G_η} |u_η|² ≤ C η` for a constant `C`, is `u_η` uniformly bounded on the
segment `{0} × [1/3, 2/3]`?
Conventions: the sequence is indexed by `n`, with widths `η n > 0` tending to `0` (shrinking domains);
points of the plane are pairs in `ℝ × ℝ` with Lebesgue measure. Subharmonic on an open set means upper
semicontinuous there and `u(c) ≤` the mean of `u` over every circle centred at `c` whose closed disc
lies in the set (the mean is an interval integral over the angle; for the nonnegative upper
semicontinuous functions considered here it is a genuine integral). Square integrability on `G_η` is
assumed so that the Bochner integral is the genuine one. Uniformly bounded means one bound `M` for
all `n` and all `y ∈ [1/3, 2/3]` (the functions are nonnegative, so only an upper bound matters).
-/

namespace OMA.S_mo_234848

/-- The open rectangle `G_η = (-η, η) × (0, 1)`. -/
def G (η : ℝ) : Set (ℝ × ℝ) := Set.Ioo (-η) η ×ˢ Set.Ioo (0 : ℝ) 1

/-- `u` is subharmonic on the open set `D`: it is upper semicontinuous on `D` and satisfies the
sub-mean value inequality on every circle whose closed disc lies in `D`. -/
def SubharmonicOn (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  UpperSemicontinuousOn u D ∧
  ∀ x y r : ℝ, 0 < r → (∀ a b : ℝ, (a - x) ^ 2 + (b - y) ^ 2 ≤ r ^ 2 → (a, b) ∈ D) →
    u (x, y) ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u (x + r * Real.cos θ, y + r * Real.sin θ)

theorem main : ∀ (η : ℕ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) (C : ℝ),
    (∀ n, 0 < η n) → Filter.Tendsto η Filter.atTop (nhds 0) →
    (∀ n, SubharmonicOn (u n) (G (η n))) →
    (∀ n, ∀ p ∈ G (η n), 0 ≤ u n p) →
    (∀ n, MeasureTheory.IntegrableOn (fun p => u n p ^ 2) (G (η n))) →
    (∀ n, ∫ p in G (η n), u n p ^ 2 ≤ C * η n) →
    ∃ M : ℝ, ∀ n, ∀ y ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), u n (0, y) ≤ M := by
  sorry

end OMA.S_mo_234848
