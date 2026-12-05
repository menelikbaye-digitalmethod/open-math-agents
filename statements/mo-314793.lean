import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# A closed form for the race between two biased random walks
Source: https://mathoverflow.net/questions/314793
Credit: @ruben-deev

The left side conditions on the jump counts at absorption. Given counts
2i+1 and 2j+1, the faster-clock race is a binomial tail among 2i+2j+1
jumps of the superposed clocks. The right side uses Lauricella's Euler
integral at the fixed parameters (3/2; 1,-1/2,-1/2; 3).
-/

namespace OMA.S_mo_314793

noncomputable def hitMass (p : ℝ) (i : ℕ) : ℝ :=
  ((Nat.choose (2 * i) i : ℝ) / (i + 1 : ℕ)) * p ^ (i + 1) * (1 - p) ^ i

noncomputable def winsGivenCounts (u : ℝ) (i j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (2 * j + 1),
    (Nat.choose (2 * i + 2 * j + 1) (2 * i + 1 + l) : ℝ) *
      u ^ (2 * i + 1 + l) * (1 - u) ^ (2 * j - l)

noncomputable def winProbability (p v : ℝ) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ,
    hitMass p i * hitMass p j * winsGivenCounts (v / (1 + v)) i j

noncomputable def lauricella (x y z : ℝ) : ℝ :=
  (8 / Real.pi) * ∫ t in (0 : ℝ)..1,
    Real.sqrt (t * (1 - t)) * Real.sqrt (1 - y * t) *
      Real.sqrt (1 - z * t) / (1 - x * t)

noncomputable def closedForm (p v : ℝ) : ℝ :=
  if p = 1 then v / (1 + v) else
    let q := 1 - p
    let a := 1 - 2 * Real.sqrt (p * q)
    let b := 1 + 2 * Real.sqrt (p * q)
    let h := b - a
    (1 + p / v) / (2 * q) -
      h ^ 2 * Real.sqrt (a * (1 + v) * (a + v * b)) /
        (32 * q ^ 2 * v * a) *
        lauricella (-h / a) (-h / (a * (1 + v))) (-h / (a + v * b))

theorem main : ∀ p v : ℝ, 1 / 2 < p → p ≤ 1 → 0 < v →
    winProbability p v = closedForm p v := by
  sorry

end OMA.S_mo_314793
