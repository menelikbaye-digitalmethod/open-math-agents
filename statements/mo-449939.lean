import Mathlib

/-!
# Integral over quotient of discrete group

Source: https://mathoverflow.net/questions/449939 (user473423, 1 July 2023)
Credit: @sobrien032

“I would like to know if under these circumstances the number
\(\frac1{\mathrm{vol}(Y/\Gamma)}\int_{Y/\Gamma}\phi(x)\,dx\)
is independent of the choice of \(\Gamma\).
If it isn't, are there canonical restrictions, under which it is?”

`main` states independence for all lattices and addresses the conditional follow-up
using free actions, the restriction explicitly suggested by the question.

Conventions
* The full isometry group consists of the distance-preserving permutations of the proper
  metric space. A lattice is a subgroup whose action is properly discontinuous and whose
  orbit space is compact. The first conjunct allows stabilizers.
* The Radon measure is a regular Borel measure. Its nonvanishing is implicit in asking for
  a normalized average. The function is continuous and real-valued, as in the scalar integral.
  Invariance of both is under every element of the full isometry group.
* The quotient measure is defined by the asker's orbit-summation prescription in the comments.
  The equation is tested on nonnegative compactly supported continuous functions, which suffice
  by taking positive and negative parts. The sum is over group elements, with multiplicities
  at points with stabilizers. For a free action it is the pushforward from a fundamental
  domain. The integral uses the descended function and the volume is the total quotient mass.
* The follow-up is conditional on failure of unrestricted independence. The second conjunct
  records independence under freeness in that event. An affirmative unrestricted result
  makes the condition moot and requires no restrictions.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_449939

/-- The group of all surjective isometries, with composition. -/
def isometryGroup (Y : Type*) [MetricSpace Y] : Subgroup (Equiv.Perm Y) where
  carrier := {g | Isometry g}
  one_mem' := isometry_id
  mul_mem' {g h} hg hh := hg.comp hh
  inv_mem' {g} hg := by
    apply Isometry.of_dist_eq
    intro x y
    simpa using (hg.dist_eq (g.symm x) (g.symm y)).symm

abbrev Iso (Y : Type*) [MetricSpace Y] := ↥(isometryGroup Y)

variable {Y : Type*} [MetricSpace Y]

abbrev OrbitSpace (Γ : Subgroup (Iso Y)) := Quotient (MulAction.orbitRel Γ Y)

def IsLattice (Γ : Subgroup (Iso Y)) : Prop :=
  ProperlyDiscontinuousSMul Γ Y ∧ CompactSpace (OrbitSpace Γ)

def ActsFreely (Γ : Subgroup (Iso Y)) : Prop :=
  ∀ (g : Γ) (y : Y), g • y = y → g = 1

/-- A function constant on orbits, regarded as a function on the quotient. -/
def descend {E : Type*} (Γ : Subgroup (Iso Y)) (f : Y → E)
    (hf : ∀ (g : Γ) (y : Y), f (g • y) = f y) : OrbitSpace Γ → E :=
  Quotient.lift f (by
    intro x y h
    obtain ⟨g, hg⟩ := h
    exact (congrArg f hg).symm.trans (hf g y))

/-- Orbit summation counts each group element once. -/
noncomputable def periodize (Γ : Subgroup (Iso Y))
    (f : CompactlySupportedContinuousMap Y ℝ≥0) : OrbitSpace Γ → ℝ≥0∞ :=
  descend Γ (fun y => ∑' g : Γ, (f (g • y) : ℝ≥0∞)) (by
    intro d y
    simp only [← mul_smul]
    exact (Equiv.mulRight d).tsum_eq (fun g : Γ => (f (g • y) : ℝ≥0∞)))

/-- Integrating the periodization equals integrating the original test function upstairs. -/
def IsQuotientMeasure [MeasurableSpace Y] (Γ : Subgroup (Iso Y))
    (μ : Measure Y) (ν : Measure (OrbitSpace Γ)) : Prop :=
  ∀ f : CompactlySupportedContinuousMap Y ℝ≥0,
    (∫⁻ q, periodize Γ f q ∂ν) = ∫⁻ y, (f y : ℝ≥0∞) ∂μ

noncomputable def average [MeasurableSpace Y] (Γ : Subgroup (Iso Y))
    (ν : Measure (OrbitSpace Γ)) (φ : C(Y, ℝ))
    (hφ : ∀ (g : Iso Y) (y : Y), φ (g • y) = φ y) : ℝ :=
  (ν Set.univ).toReal⁻¹ * ∫ q, descend Γ φ (fun g => hφ g.val) q ∂ν

universe u

def Independence (free : Prop) : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [Measure.Regular μ], μ ≠ 0 →
    (∀ g : Iso Y, MeasurePreserving (fun y : Y => g • y) μ μ) →
    ∀ (φ : C(Y, ℝ)) (hφ : ∀ (g : Iso Y) (y : Y), φ (g • y) = φ y)
      (Γ₁ Γ₂ : Subgroup (Iso Y)), IsLattice Γ₁ → IsLattice Γ₂ →
      (free → ActsFreely Γ₁) → (free → ActsFreely Γ₂) →
      ∀ (ν₁ : Measure (OrbitSpace Γ₁)) (ν₂ : Measure (OrbitSpace Γ₂)),
        IsQuotientMeasure Γ₁ μ ν₁ → IsQuotientMeasure Γ₂ μ ν₂ →
        average Γ₁ ν₁ φ hφ = average Γ₂ ν₂ φ hφ

theorem main : Independence.{u} False ∧ (¬ Independence.{u} False → Independence.{u} True) := by
  sorry

end OMA.S_mo_449939
