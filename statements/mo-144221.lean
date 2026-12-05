import Mathlib

/-!
# MathOverflow 144221

Source: https://mathoverflow.net/questions/144221

For a compact metric space `(X, d)` and a continuous monotone function
`h` with `h(0) = 0`, the covering energy `L(d, h)` is the limit as
`ε → 0` of the infimum of sums `h(a₁) + ⋯ + h(aₙ)` over finite covers
of `X` by open balls of radii `aᵢ < ε`.

A Peano space is a compact, connected, locally connected metrizable
space. If `X` and `Y` are Peano spaces, and every metric inducing the
topology of `X` has a matching metric on `Y` with the same covering
energies `L(·, h)` for every such `h` (and vice versa), must there
exist nonempty open sets `U ⊆ X` and `V ⊆ Y` that are homeomorphic?
-/

namespace OMA.S_mo_144221

/-- A function `d` is a metric on `X`. -/
def IsMetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧
  (∀ x y, d x y = 0 → x = y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

/-- The metric `d` induces the given topology on `X`. -/
def InducesTopology {X : Type} [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, {y | d x y < ε} ⊆ s

/-- Infimal `h`-cost of a finite cover of `X` by open `d`-balls of radius less than `ε`. -/
noncomputable def coveringEnergy {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ) (ε : ℝ) :
    ENNReal :=
  sInf { ∑ p ∈ s, ENNReal.ofReal (h p.2) |
    (s : Finset (X × ℝ))
    (_ : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 < ε)
    (_ : ∀ x : X, ∃ p ∈ s, d x p.1 < p.2) }

/-- The covering energy `L(d, h)`, obtained as the monotone limit of
`coveringEnergy` as the radius bound tends to zero. -/
noncomputable def L {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ) : ENNReal :=
  ⨆ n : ℕ, coveringEnergy d h ((n + 1 : ℝ)⁻¹)

theorem main :
    ∀ (X Y : Type)
      [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      [LocallyConnectedSpace X] [TopologicalSpace.MetrizableSpace X]
      [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
      [LocallyConnectedSpace Y] [TopologicalSpace.MetrizableSpace Y],
      (∀ (d : X → X → ℝ), IsMetric d → InducesTopology d →
        ∃ (d' : Y → Y → ℝ), IsMetric d' ∧ InducesTopology d' ∧
          ∀ (h : ℝ → ℝ), Continuous h → Monotone h → h 0 = 0 →
            (∀ t, 0 ≤ h t) → L d h = L d' h) →
      (∀ (d : Y → Y → ℝ), IsMetric d → InducesTopology d →
        ∃ (d' : X → X → ℝ), IsMetric d' ∧ InducesTopology d' ∧
          ∀ (h : ℝ → ℝ), Continuous h → Monotone h → h 0 = 0 →
            (∀ t, 0 ≤ h t) → L d h = L d' h) →
      ∃ (U : Set X) (V : Set Y),
        IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
          Nonempty (U ≃ₜ V) := by
  sorry

end OMA.S_mo_144221
