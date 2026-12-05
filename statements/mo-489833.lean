import Mathlib

/-!
# Finite contracting families covering a compact metric space

Source: https://mathoverflow.net/questions/489833
Credit: @petepp2

A collection `ℱ` of maps `X → X` (not necessarily continuous) on a metric space `X` is contracting
if for every `ε > 0` there is `n` such that `diam(f₁ ∘ ⋯ ∘ fₙ (X)) < ε` for all
`f₁, …, fₙ ∈ ℱ`. Does every compact metric space `X` without isolated points admit a finite
contracting family `ℱ` with `X = ⋃_{f ∈ ℱ} f(X)`?

We state the positive answer. A finite family is indexed by `Fin k`; compositions are indexed by
words `w` in `Fin k`.
-/

namespace OMA.S_mo_489833

/-- The composition `f_{w₁} ∘ ⋯ ∘ f_{wₙ}` along a word `w`. -/
def comp {X : Type} {k : ℕ} (f : Fin k → X → X) : List (Fin k) → X → X
  | [] => id
  | i :: w => f i ∘ comp f w

/-- The family `f` is contracting. -/
def Contracting {X : Type} [MetricSpace X] {k : ℕ} (f : Fin k → X → X) : Prop :=
  ∀ ε > 0, ∃ n : ℕ, ∀ w : List (Fin k), w.length = n → Metric.diam (Set.range (comp f w)) < ε

/-- MathOverflow 489833: every compact metric space without isolated points is the union of the
images of a finite contracting family of maps. -/
theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X],
    (∀ x : X, (nhdsWithin x {x}ᶜ).NeBot) →
    ∃ k : ℕ, ∃ f : Fin k → X → X, Contracting f ∧ (⋃ i, Set.range (f i)) = Set.univ := by
  sorry

end OMA.S_mo_489833
