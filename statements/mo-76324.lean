import Mathlib

/-!
# Condorcet winners under central symmetry of voter preferences

Source: https://mathoverflow.net/questions/76324
Credit: @marcusbuffett

Voters in the plane prefer the nearer candidate. Central symmetry of the
voter distribution, together with positive mass on each nonempty open
set, suffices for a strict Condorcet winner among three candidates when
one candidate is uniquely closest to the center. The candidate
configuration can be arbitrary subject to that condition. With radial
ties allowed there is always a weak winner, counting ties in pairwise
distances as weak preferences.
-/

namespace OMA.S_mo_76324

open MeasureTheory

def squaredDistance (x y : ℝ × ℝ) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

def reflection (c x : ℝ × ℝ) : ℝ × ℝ :=
  (2 * c.1 - x.1, 2 * c.2 - x.2)

theorem main :
    ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
      (c : ℝ × ℝ) (a : Fin 3 → ℝ × ℝ),
      μ.map (reflection c) = μ →
      (∃ i : Fin 3, ∀ j : Fin 3,
        (1 / 2 : ENNReal) ≤ μ {x | squaredDistance x (a i) ≤ squaredDistance x (a j)}) ∧
      (∀ i : Fin 3, (∀ j ≠ i, squaredDistance c (a i) < squaredDistance c (a j)) →
        ∀ j ≠ i,
        (1 / 2 : ENNReal) < μ {x | squaredDistance x (a i) < squaredDistance x (a j)}) := by
  sorry

end OMA.S_mo_76324
