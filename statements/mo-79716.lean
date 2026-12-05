import Mathlib

/-!
# Do aperiodic dynamical systems have the marker property?

Source: https://mathoverflow.net/questions/79716
Credit: @petepp2

Let `X` be a compact Hausdorff space and `T : X → X` continuous. An open set `U ⊆ X` is an
`n`-marker if the sets `T^{-i}(U)` (`1 ≤ i ≤ n`) are pairwise disjoint and the sets `T^{-i}(U)`
(`1 ≤ i ≤ m`) cover `X` for some `m ≥ n`. The system has the marker property if it has open
`n`-markers for every `n`. Does every aperiodic system (no periodic points) have the marker
property? We state the positive answer.
-/

namespace OMA.S_mo_79716

/-- `U` is an `n`-marker for `T`. -/
def IsMarker {X : Type} (T : X → X) (n : ℕ) (U : Set X) : Prop :=
  (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j → Disjoint (T^[i] ⁻¹' U) (T^[j] ⁻¹' U)) ∧
    ∃ m, n ≤ m ∧ ∀ x, ∃ i, 1 ≤ i ∧ i ≤ m ∧ T^[i] x ∈ U

/-- MathOverflow 79716: every aperiodic topological dynamical system has the marker property. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (T : X → X),
    Continuous T → (∀ x : X, ∀ k : ℕ, 1 ≤ k → T^[k] x ≠ x) →
    ∀ n : ℕ, 1 ≤ n → ∃ U : Set X, IsOpen U ∧ IsMarker T n U := by
  sorry

end OMA.S_mo_79716
