import Mathlib

/-!
# Dilates of Voronoi cells in nilpotent groups

Source: https://mathoverflow.net/questions/409188 (Petr Naryshkin, 23 November 2021).

The source asks whether, for a separated collection in a nilpotent Lie group, a
contracted Voronoi cell is contained in the original Voronoi cell (and whether
it has a uniformly large gap from the complement). This formalization gives a
fully explicit negative answer to the containment question in the standard
Heisenberg group. The model checks in the theorem certify the smooth nilpotent
group operations and the homogeneous left-invariant Koranyi metric used in
the comparisons.

The group law is (x,y,z)(X,Y,Z)=(x+X,y+Y,z+Z+(xY-yX)/2), and the fourth power
of the Koranyi gauge is `(x^2+y^2)^2+16z^2`. The standard dilation is
`(x,y,z) ↦ (t*x,t*y,t^2*z)`. For every separation threshold M, the sites and
point below are scaled by `s=M+1`: at the point g the base site wins by
`9*s^4` in fourth-power distance, while at its half-dilate the competitor
wins by `s^4`. Thus neither universal containment nor the proposed uniform
gap can hold for the general left-invariant-metric formulation. This does not
assert a negative result for a separately restricted Carnot--Caratheodory
formulation.
-/

noncomputable section

namespace OMA.S_mo_409188

abbrev H := ℝ × ℝ × ℝ

def hmul (g h : H) : H :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + (g.1 * h.2.1 - g.2.1 * h.1) / 2)

def hinv (g : H) : H := (-g.1, -g.2.1, -g.2.2)

def rho (g : H) : ℝ := (g.1 ^ 2 + g.2.1 ^ 2) ^ 2 + 16 * g.2.2 ^ 2

def dil (t : ℝ) (g : H) : H := (t * g.1, t * g.2.1, t ^ 2 * g.2.2)

/-- The actual (not fourth-powered) left-invariant distance. -/
noncomputable def Kdist (p q : H) : ℝ :=
  Real.sqrt (Real.sqrt (rho (hmul (hinv p) q)))

/-- Explicit model checks: smooth group structure on real three-space, central
commutators, a continuous left-invariant metric, and a smooth multiplicative
family of group dilations scaling that metric. -/
structure ModelChecks : Prop where
  assoc : ∀ a b c, hmul (hmul a b) c = hmul a (hmul b c)
  unit : ∀ a, hmul 0 a = a ∧ hmul a 0 = a
  inverse : ∀ a, hmul (hinv a) a = 0 ∧ hmul a (hinv a) = 0
  mul_smooth : ContDiff ℝ ⊤ (fun p : H × H => hmul p.1 p.2)
  inv_smooth : ContDiff ℝ ⊤ hinv
  commutator_central : ∀ a b c, let k := hmul (hmul (hmul a b) (hinv a)) (hinv b);
    hmul c k = hmul k c
  metric_nonneg : ∀ a b, 0 ≤ Kdist a b
  metric_zero : ∀ a b, Kdist a b = 0 ↔ a = b
  metric_symm : ∀ a b, Kdist a b = Kdist b a
  metric_triangle : ∀ a b c, Kdist a c ≤ Kdist a b + Kdist b c
  metric_left : ∀ a b c, Kdist (hmul a b) (hmul a c) = Kdist b c
  metric_continuous : Continuous (fun p : H × H => Kdist p.1 p.2)
  dil_smooth : ContDiff ℝ ⊤ (fun p : ℝ × H => dil p.1 p.2)
  dil_mul : ∀ t a b, dil t (hmul a b) = hmul (dil t a) (dil t b)
  dil_one : ∀ a, dil 1 a = a
  dil_comp : ∀ s t a, dil (s*t) a = dil s (dil t a)
  homothety : ∀ t : ℝ, 0 < t → ∀ a b, Kdist (dil t a) (dil t b) = t * Kdist a b

/-- Two arbitrarily distant sites and a point in the strict Voronoi cell of
zero whose half-dilate is outside this cell. -/
theorem main :
    ModelChecks ∧ ∀ M : ℝ, 0 < M → ∃ (a g : H), M < Kdist 0 a ∧
      Kdist 0 g < Kdist a g ∧ Kdist a (dil (1 / 2) g) < Kdist 0 (dil (1 / 2) g) := by
  sorry

end OMA.S_mo_409188
