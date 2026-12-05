import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Constructions

/-!
# A common family for two Borel representations

Source: https://mathoverflow.net/questions/66390/is-this-observation-about-the-borel-hierarchy-trivial
-/

open Set

namespace OMA.S_mo_66390

/-- `IsSigma k s` is membership in the boldface class `Σ⁰_(k+1)`. -/
def IsSigma {α : Type*} [TopologicalSpace α] : ℕ → Set α → Prop
  | 0, s => IsOpen s
  | k + 1, s => ∃ A : ℕ → Set α, (∀ i, IsSigma k (A i)ᶜ) ∧ s = ⋃ i, A i

/-- For positive `n`, `IsDelta n s` says that both `s` and its complement are `Σ⁰_n`. -/
def IsDelta {α : Type*} [TopologicalSpace α] (n : ℕ) (s : Set α) : Prop :=
  IsSigma (n - 1) s ∧ IsSigma (n - 1) sᶜ

/-- A union of intersections and an intersection of unions of boldface `Δ⁰_n` sets
represent the same subset of Baire space. Can the two representations use one family? -/
theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (S : Set (ℕ → ℕ)) (X Y : ℕ → ℕ → Set (ℕ → ℕ)),
      (∀ i j, IsDelta n (X i j)) →
      (∀ i j, IsDelta n (Y i j)) →
      S = (⋃ i, ⋂ j, X i j) →
      S = (⋂ i, ⋃ j, Y i j) →
      ∃ Z : ℕ → ℕ → Set (ℕ → ℕ),
        (∀ i j, IsDelta n (Z i j)) ∧
        S = (⋃ i, ⋂ j, Z i j) ∧ S = (⋂ i, ⋃ j, Z i j) := by
  sorry

end OMA.S_mo_66390
