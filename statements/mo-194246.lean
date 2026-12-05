import Mathlib
/-! # The geometry of the holomorph of a Lie group
https://mathoverflow.net/questions/194246

Product-conformality on the holomorph of the real additive group, in affine coordinates. -/
namespace OMA.S_mo_194246
open scoped ContDiff
abbrev Plane := ℝ × ℝ
def carrier : Set Plane := {p | p.2 ≠ 0}
def compose (p q : Plane) : Plane := (p.1 + p.2*q.1, p.2*q.2)
def push (p u : Plane) : Plane := (p.2*u.1, p.2*u.2)
structure Metric where
  xx : Plane → ℝ
  xy : Plane → ℝ
  yy : Plane → ℝ
  smoothXX : ContDiffOn ℝ ∞ xx carrier
  smoothXY : ContDiffOn ℝ ∞ xy carrier
  smoothYY : ContDiffOn ℝ ∞ yy carrier
  positive : ∀ p ∈ carrier, ∀ u : Plane, u ≠ 0 → 0 < xx p*u.1^2 + 2*xy p*u.1*u.2 + yy p*u.2^2
def Metric.pair (g : Metric) (p u v : Plane) : ℝ := g.xx p*u.1*v.1 + g.xy p*(u.1*v.2 + u.2*v.1) + g.yy p*u.2*v.2
def Metric.LeftInvariant (g : Metric) : Prop := ∀ p ∈ carrier, ∀ q ∈ carrier, ∀ u v, g.pair (compose p q) (push p u) (push p v) = g.pair q u v
theorem main : ∀ g : Metric, g.LeftInvariant →
    ∃ (h k : ℝ → ℝ) (f : Plane → ℝ),
      ContDiff ℝ ∞ h ∧ ContDiffOn ℝ ∞ k {a | a ≠ 0} ∧ ContDiffOn ℝ ∞ f carrier ∧
      (∀ x, 0 < h x) ∧ (∀ a ≠ 0, 0 < k a) ∧ (∀ p ∈ carrier, 0 < f p) ∧
      (∀ b x, h (b+x) = h x) ∧ (∀ a ≠ 0, ∀ t ≠ 0, k (a*t)*a^2 = k t) ∧
      ∀ p ∈ carrier, ∀ u v : Plane,
        g.pair p u v = f p * (h p.1*u.1*v.1 + k p.2*u.2*v.2) := by sorry
end OMA.S_mo_194246
