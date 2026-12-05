import Mathlib

/-!
# Extremal monotone rearrangements with paired level masses

Source: https://mathoverflow.net/questions/385193

The mass of a level is the length of its level set. Every finite probability
law on the unit interval occurs for a step function, by placing its masses on
successive intervals. In the increasing rearrangement, level x occupies the
interval from its strictly lower cumulative mass to its inclusive cumulative
mass. The decreasing rearrangement reflects those intervals about 1/2.
Their overlap therefore computes the integral in the question, including
ties and positive mass at 1/2. The proposed optimizer may have zero mass at
one of its three levels.
-/

namespace OMA.S_mo_385193

abbrev Law := ℝ →₀ ℝ

noncomputable section

open scoped Classical

/-- Admissible level masses with the specified split at complementary levels. -/
def Admissible (w : Law) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∀ x ∈ w.support, x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∑ x ∈ w.support, w x) = 1 ∧
  ∀ x ∈ Set.Ioc (1 / 2 : ℝ) 1,
    w x = x * (w x + w (1 - x)) ∧
    w (1 - x) = (1 - x) * (w x + w (1 - x))

/-- Lebesgue measure of the points whose step value is strictly below x. -/
def below (w : Law) (x : ℝ) : ℝ :=
  ∑ y ∈ w.support.filter (· < x), w y

/-- Length of the overlap between the increasing x-level and decreasing y-level. -/
def overlap (w : Law) (x y : ℝ) : ℝ :=
  max 0 (min (below w x + w x) (1 - below w y) -
    max (below w x) (1 - (below w y + w y)))

/-- Integral of the p-th power of the difference of the two rearrangements. -/
def spread (p : ℝ) (w : Law) : ℝ :=
  ∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * |x - y| ^ p

/-- The proposed family, parameterized by a complementary pair and the mass at 1. -/
def threeLevels (x q : ℝ) : Law :=
  Finsupp.single 1 q + Finsupp.single x ((1 - q) * x) +
    Finsupp.single (1 - x) ((1 - q) * (1 - x))

/-- For each real p > 1 the proposed three-level family attains the full supremum. -/
theorem main : ∀ p : ℝ, 1 < p →
    ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels x q) := by
  sorry

end
end OMA.S_mo_385193
