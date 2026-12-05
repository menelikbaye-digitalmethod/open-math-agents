import Mathlib

/-!
# The almost-sure counting law in Littlewood's metric problem

Source: https://mathoverflow.net/questions/393198
Credit: @romechenko

With the distance to the nearest integer, the single-trial probability
is `4 t * (1 - log (4 t))` for `0 < t ≤ 1/4`. The factor four is the
density on the square of distances. Summing at `t = ε/n` gives
`2 ε (log N)^2` to leading order. The almost-sure counting estimate
of Wang and Yu, as presented in the appendix of
https://arxiv.org/abs/2203.10380, gives this asymptotic for each
positive `ε`. Monotonicity and rational approximation make the
conclusion simultaneous in `ε`.
-/

namespace OMA.S_mo_393198

open Filter MeasureTheory
open scoped Topology

noncomputable def nearestIntDist (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

def unitSquare : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1}

noncomputable def errorProd (p : ℝ × ℝ) (n : ℕ) : ℝ :=
  nearestIntDist (n * p.1) * nearestIntDist (n * p.2)

noncomputable def approximationCount (p : ℝ × ℝ) (ε : ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => errorProd p n < ε / n).card

theorem main :
    (∀ (n : ℕ) (t : ℝ), 0 < n → 0 < t → t ≤ 1 / 4 →
      ((volume.restrict unitSquare) {p | errorProd p n < t}).toReal =
        4 * t * (1 - Real.log (4 * t))) ∧
    (∀ᵐ p ∂(volume.restrict unitSquare), ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun N : ℕ => (approximationCount p ε N : ℝ) / (2 * ε * (Real.log N) ^ 2))
        atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_393198
