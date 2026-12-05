import Mathlib

/-!
# The Bing–Borsuk conjecture in dimensions at least six

Source: https://mathoverflow.net/questions/515439

This is the compact metric form of the Bing–Borsuk conjecture in the range of the
announced Bryant–Ferry construction. The dimension is Lebesgue covering dimension.
The absolute neighborhood retract condition is taken in the category of metrizable
spaces, and the conclusion gives charts modeled on Euclidean n-space.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_515439

/-- Every finite open cover has a finite open refinement of multiplicity at most `n + 1`. -/
def CoveringDimLE (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∃ (m : ℕ) (V : Fin m → Set X),
      (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = Set.univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ x : X, Nat.card {j : Fin m // x ∈ V j} ≤ n + 1

/-- Every closed embedding into a metric space has a retraction on an open neighborhood. -/
def IsANR (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (e : X → Y), Topology.IsClosedEmbedding e →
    ∃ (U : Set Y) (_ : IsOpen U) (h : Set.range e ⊆ U) (r : U → X),
      Continuous r ∧ ∀ x : X, r ⟨e x, h ⟨x, rfl⟩⟩ = x

theorem main :
    ∀ (n : ℕ), 6 ≤ n →
    ∀ (X : Type) [MetricSpace X] [CompactSpace X], Nonempty X →
      (∀ x y : X, ∃ e : X ≃ₜ X, e x = y) →
      IsANR X → CoveringDimLE X n → (∀ m < n, ¬ CoveringDimLE X m) →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) := by
  sorry

end OMA.S_mo_515439
