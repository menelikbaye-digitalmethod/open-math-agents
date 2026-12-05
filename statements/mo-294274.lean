import Mathlib

/-!
# Convolution roots and one-parameter convolution semigroups on topological groups

Source: https://mathoverflow.net/questions/294274
Credit: @h4-12

Let `G` be a topological group. A Borel probability measure `μ` on `G` is called *strongly
infinitely divisible* (SID) if `μ` is infinitely divisible and every Borel probability measure `ν`
on `G` satisfying `ν^{*n} = μ` for some natural number `n ≥ 1` is also infinitely divisible.
It is called *super-strongly infinitely divisible* (SSID) if `μ` is infinitely divisible and every
such convolution root `ν` embeds at `t = 1` in a one-parameter convolution semigroup
`(ν_t)_{t ≥ 0}` of Borel probability measures on `G`.

The primary question asks whether every SID probability measure on `G` is SSID. (The source also
conditionally asks whether, if this holds, one can require `(ν_t)_{t ≥ 0}` to be continuous;
because the primary statement is false, that conditional question is moot.)

Note on conventions: Borel convolution `μ ∗ₘ ν` requires multiplication `(x, y) ↦ x * y` to be
measurable on `G × G` with the product Borel σ-algebra, which holds automatically when `G` is
second-countable. We include `SecondCountableTopology G` in the universal statement; since `main`
is false even under this restriction, this makes the disproof stronger.
-/

namespace OMA.S_mo_294274

open MeasureTheory
open scoped MeasureTheory

/-- The `n`-fold multiplicative convolution power of a measure `μ` on a monoid `G`. -/
noncomputable def convPow {G : Type*} [Monoid G] [MeasurableSpace G]
    (μ : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 1
  | 1 => μ
  | n + 1 => (convPow μ n) ∗ₘ μ

/-- A Borel probability measure `μ` on `G` is infinitely divisible if it has an `n`-th
convolution root (which is a probability measure) for every `n ≥ 1`. -/
def IsInfinitelyDivisible (G : Type*) [Monoid G] [MeasurableSpace G] (μ : Measure G) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 0 < n → ∃ ν : Measure G, IsProbabilityMeasure ν ∧ convPow ν n = μ

/-- A Borel probability measure `μ` on `G` is strongly infinitely divisible (SID) if `μ` is
infinitely divisible and every `n`-th convolution root `ν` of `μ` (`n ≥ 1`) is infinitely
divisible. -/
def IsSID (G : Type*) [Monoid G] [MeasurableSpace G] (μ : Measure G) : Prop :=
  IsInfinitelyDivisible G μ ∧
    ∀ n : ℕ, 0 < n → ∀ ν : Measure G,
      IsProbabilityMeasure ν → convPow ν n = μ → IsInfinitelyDivisible G ν

/-- A family `(ν_t)_{t ≥ 0}` of probability measures on `G` is a one-parameter convolution
semigroup if `ν_{s + t} = ν_s ∗ₘ ν_t` for all `s, t ≥ 0`. -/
def IsOneParamConvSemigroup (G : Type*) [Monoid G] [MeasurableSpace G]
    (ν : ℝ → Measure G) : Prop :=
  (∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (ν t)) ∧
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ν (s + t) = (ν s) ∗ₘ (ν t)

/-- A Borel probability measure `μ` on `G` is super-strongly infinitely divisible (SSID) if `μ` is
infinitely divisible and every `n`-th convolution root `ν` of `μ` (`n ≥ 1`) embeds at `t = 1`
in a one-parameter convolution semigroup of probability measures on `G`. -/
def IsSSID (G : Type*) [Monoid G] [MeasurableSpace G] (μ : Measure G) : Prop :=
  IsInfinitelyDivisible G μ ∧
    ∀ n : ℕ, 0 < n → ∀ ν : Measure G,
      IsProbabilityMeasure ν → convPow ν n = μ →
        ∃ f : ℝ → Measure G, IsOneParamConvSemigroup G f ∧ f 1 = ν

theorem main :
    ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G), IsSID G μ → IsSSID G μ := by
  sorry

end OMA.S_mo_294274
