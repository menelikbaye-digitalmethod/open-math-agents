import Mathlib

/-!
# Uniform approximation of separately continuous functions on zero-dimensional spaces

Source: https://mathoverflow.net/questions/218554
Credit: @jwr404

Let `X` and `Y` be zero-dimensional (equivalently, for compact Hausdorff spaces, totally
disconnected) compact metrizable spaces, and let `f : X × Y → ℝ` be a bounded separately
continuous function. The problem asks whether there exists a separately continuous function
`g : X × Y → ℝ` with countable image such that `sup_{p ∈ X × Y} |f p - g p| < 1`.
(We formalize the primary bounded/countable-image version; the post also notes the
unbounded and finite-image variants.)
-/

namespace OMA.S_mo_218554

/-- A function `f : X × Y → Z` is separately continuous if all horizontal and vertical
sections are continuous. -/
def SeparatelyContinuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X × Y → Z) : Prop :=
  (∀ x : X, Continuous (fun y : Y => f (x, y))) ∧
    (∀ y : Y, Continuous (fun x : X => f (x, y)))

theorem main :
    ∀ (X Y : Type)
      [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [TotallyDisconnectedSpace X]
      [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
      [TotallyDisconnectedSpace Y]
      (f : X × Y → ℝ),
      Bornology.IsBounded (Set.range f) →
      SeparatelyContinuous f →
      ∃ g : X × Y → ℝ,
        SeparatelyContinuous g ∧
        (Set.range g).Countable ∧
        ∃ c : ℝ, c < 1 ∧ ∀ p : X × Y, |f p - g p| ≤ c := by
  sorry

end OMA.S_mo_218554
