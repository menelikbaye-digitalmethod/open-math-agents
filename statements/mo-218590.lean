import Mathlib

/-!
# A problem of Keisler and Tarski

Source: https://mathoverflow.net/questions/218590
Credit: @ssepic

The question (Keisler and Tarski 1964, also Mazur 1952): let `κ` be the least cardinal such that
there is a sequentially continuous but discontinuous map from `2^κ` to `[0, 1]`. Must `κ` admit a
total diffused probability measure, i.e. a countably additive probability measure defined on
every subset of `κ` that vanishes on singletons?

Conventions:
* `2^κ` is the Cantor cube `κ.out → Bool` with the product topology (`Bool` is discrete),
  which is the source's `2^X` of indicator functions `1_A` of subsets `A ⊆ κ`.
* `[0, 1]` is `unitInterval` with its usual topology.
* A total probability measure on `κ` is a `Measure` for the σ-algebra `⊤` of all subsets
  (so it is countably additive, as in the source's remark that `A_n → A` gives
  `m(A_n) → m(A)`), with total mass `1`; diffused means `μ {x} = 0` for every point `x`.
* "the least cardinal such that ..." is `IsLeast`; if no such cardinal exists the statement
  holds vacuously, as the question presupposes the cardinal.

The question's rewording "is `κ` real valued measurable" is the same claim: by the result quoted
in the comments (Balcar and Hušek), the least such `κ` is at most the least real-valued
measurable cardinal, and the least cardinal carrying a diffused total probability measure is
real-valued measurable. We state the first form, as asked.
-/

namespace OMA.S_mo_218590

open MeasureTheory

universe u

/-- `κ` is sequential: the Cantor cube `2^κ` admits a map to `[0, 1]` that is sequentially
continuous but not continuous. -/
def IsSequentialCard (κ : Cardinal.{u}) : Prop :=
  ∃ f : (κ.out → Bool) → unitInterval, SeqContinuous f ∧ ¬ Continuous f

/-- `κ` admits a total diffused probability measure: a countably additive probability measure
on all subsets of `κ` vanishing on every singleton. -/
def AdmitsDiffusedProbabilityMeasure (κ : Cardinal.{u}) : Prop :=
  ∃ μ : @Measure κ.out ⊤, μ Set.univ = 1 ∧ ∀ x : κ.out, μ {x} = 0

/-- The least cardinal `κ` for which `2^κ → [0, 1]` has a sequentially continuous but
discontinuous map admits a total diffused probability measure. -/
theorem main :
    ∀ κ : Cardinal.{u}, IsLeast {c : Cardinal.{u} | IsSequentialCard c} κ →
      AdmitsDiffusedProbabilityMeasure κ := by
  sorry

end OMA.S_mo_218590
