import Mathlib

/-!
Source: https://mathoverflow.net/questions/296905
Credit: @joaonevess

Question: With notations as above, is it possible to express the measure
$(\mu * \nu)_h$ in terms of the families $(\mu_h)_{h \in H}$ and $(\nu_h)_{h \in H}$?
The follow-up asks: To give a clearer view of what I am interested in, imagine
that $(\mu_t)_{t \ge 0}$ is a semigroup of probabilities on $G$. Since
$(p_* \mu_t)_{t \ge 0}$ is a semigroup on $H$, I found it natural to ask whether
the semigroup property is transmitted in any way (not necessarily as a semigroup
property again) to the fibers.

The answer on atomic quotient measures explains the role of the quotient
weights. The answer discussing Brownian semigroups reads the follow-up as asking
whether the fiber families determine the output fibers in the semigroup setting
as well. The disproof uses deterministic continuous drifts in the real plane,
with the same two input kernels at every time and conflicting output measures at
a common quotient atom. It therefore applies even to entire time-indexed input
families.

We use additive notation for the group operations, without assuming
commutativity. The projection is represented by a quotient homomorphism onto
a Hausdorff topological group, so its kernel is closed and normal. The Borel
probabilities and their regularity are Mathlib's measure predicates. The fiber
family is a measurable kernel of regular probabilities, concentrated on the
fibers almost everywhere for the pushforward and integrating to the given
measure on each Borel set. The question assumes that disintegrations are
available, so the rules take actual disintegrations as inputs. A rule may depend
on the projection and on the input kernels, but receives no quotient weights.
In the semigroup question it can use all of the input kernels and both times.
Nonnegative real time is used, with the identity Dirac mass at zero and
convolution as the semigroup operation. The question has no numerical data.
-/
namespace OMA.S_mo_296905

open MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

def RegularProbability {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ μ.Regular

def Disintegrates {G H : Type*} [TopologicalSpace G] [MeasurableSpace G] [MeasurableSpace H]
    (q : G → H) (μ : Measure G) (K : Kernel H G) : Prop :=
  (∀ h, RegularProbability (K h)) ∧
    (∀ᵐ h ∂μ.map q, K h (q ⁻¹' {h}) = 1) ∧
    (∀ B, MeasurableSet B → μ B = ∫⁻ h, K h B ∂μ.map q)

def FiberRule {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace H] (q : G → H) : Prop :=
  ∃ rule : Kernel H G → Kernel H G → Kernel H G,
    ∀ (μ ν : Measure G) (K L : Kernel H G),
      RegularProbability μ → RegularProbability ν →
      Disintegrates q μ K → Disintegrates q ν L →
      Disintegrates q (Measure.conv μ ν) (rule K L)

def IsConvolutionSemigroup {G : Type*} [AddGroup G] [MeasurableSpace G]
    (μ : ℝ≥0 → Measure G) : Prop :=
  μ 0 = Measure.dirac 0 ∧ ∀ s t, μ (s + t) = Measure.conv (μ s) (μ t)

def SemigroupFiberRule {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace H] (q : G → H) : Prop :=
  ∃ rule : (ℝ≥0 → Kernel H G) → (ℝ≥0 → Kernel H G) → ℝ≥0 → ℝ≥0 → Kernel H G,
    ∀ (μ ν : ℝ≥0 → Measure G) (K L : ℝ≥0 → Kernel H G),
      IsConvolutionSemigroup μ → IsConvolutionSemigroup ν →
      (∀ t, RegularProbability (μ t) ∧ Disintegrates q (μ t) (K t)) →
      (∀ t, RegularProbability (ν t) ∧ Disintegrates q (ν t) (L t)) →
      ∀ s t, Disintegrates q (Measure.conv (μ s) (ν t)) (rule K L s t)

theorem main :
    ∀ (G H : Type) [AddGroup G] [AddGroup H]
      [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalAddGroup G]
      [IsTopologicalAddGroup H] [T2Space H]
      [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
      (q : G →+ H), IsQuotientMap q → (FiberRule q ∧ SemigroupFiberRule q) := by
  sorry

end OMA.S_mo_296905
