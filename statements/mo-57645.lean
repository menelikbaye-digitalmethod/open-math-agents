import Mathlib

/-!
# About maximal invariant statistics on a group family

Source: https://mathoverflow.net/questions/57645
Credit: @jaredwilder

READING CHOICES:
- The source asks if a maximal invariant is maximal ancillary and if it is greatest ancillary when the translated probability family is statistically complete.
- The questioner's clarification specifies a space G^n. We work over an arbitrary measurable G-space X, encompassing the diagonal action on G^n.
- The author's P_g(A) = P(gA) is the same family as pushforward by g because inversion permutes group parameters.
- Statistical completeness is the standard equivalent version saying that any integrable real statistic whose expectation is independent of the parameter equals that expectation almost surely.
- Maximal invariant means invariant under G and separates G-orbits.
- Ancillarity means the entire distribution of the statistic is independent of the group parameter, not merely its expectation.
- Greatest ancillary means every ancillary statistic with standard Borel codomain factors through the invariant statistic almost surely for every parameter; this is stronger than maximality.
- The standard Borel assumption is the ordinary measurable range convention for real or finite-dimensional statistics, and rules out exotic non-Dirac zero-one laws.
-/

namespace OMA.S_mo_57645

open MeasureTheory
open scoped MeasureTheory

universe u v w z

def CompleteFamily {Θ X : Type*} [MeasurableSpace X] (P : Θ → Measure X) : Prop :=
  ∀ (f : X → ℝ) (c : ℝ),
    (∀ θ, Integrable f (P θ)) →
    (∀ θ, ∫ x, f x ∂ P θ = c) →
    ∀ θ, f =ᵐ[P θ] (fun _ => c)

noncomputable def ShiftFamily {G : Type u} {X : Type v} [Group G] [MulAction G X]
    [MeasurableSpace X] (P : Measure X) (g : G) : Measure X :=
  Measure.map (fun x => g • x) P

def MaximalInvariant {G : Type u} {X : Type v} {Y : Type w}
    [Group G] [MulAction G X] (I : X → Y) : Prop :=
  (∀ (g : G) (x : X), I (g • x) = I x) ∧
  (∀ (x y : X), I x = I y → ∃ g : G, y = g • x)

/-- In a statistically complete translated probability family, a measurable maximal
invariant is ancillary and is greatest among standard-Borel-valued ancillary statistics. -/
theorem main :
    ∀ {G : Type u} {X : Type v} {Y : Type w}
    [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (I : X → Y) (hImeas : Measurable I)
    (hImax : MaximalInvariant (G := G) I)
    (hcomp : CompleteFamily (ShiftFamily (G := G) P)),
    (∀ g h : G, Measure.map I (ShiftFamily P g) = Measure.map I (ShiftFamily P h)) ∧
    (∀ {Z : Type z} [MeasurableSpace Z] [StandardBorelSpace Z] (S : X → Z),
      Measurable S →
      (∀ g h : G, Measure.map S (ShiftFamily P g) = Measure.map S (ShiftFamily P h)) →
      ∃ F : Y → Z, Measurable F ∧ ∀ g : G, S =ᵐ[ShiftFamily P g] (F ∘ I)) := by
  sorry

end OMA.S_mo_57645
