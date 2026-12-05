import Mathlib

/-!
# What is known about first return times to Markov partitions for Anosov diffeomorphisms?
Source: https://mathoverflow.net/questions/16110

We state two properties of the actual first return after an exit. The rectangles
may overlap on their boundaries; `cell` chooses one containing the point. The
set `P x` represents the local stable plaque of `x` in its rectangle. The two
geometric hypotheses below are containment in that rectangle and the forward
stable-plaque inclusion of the Markov property at transitions away from the
boundaries. The second conclusion is stable saturation on the forward
unambiguously coded locus; no analogous unstable saturation is asserted.
-/

open MeasureTheory Set

namespace OMA.S_mo_16110

theorem main :
    ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (T : α → α) (k : ℕ) (C : Fin k → Set α) (cell : α → Fin k)
      (P : α → Set α),
    MeasurePreserving T μ μ → (∀ i, MeasurableSet (C i)) →
    (∀ x, x ∈ C (cell x)) → (∀ x, P x ⊆ C (cell x)) →
    (∀ x, (∀ i, x ∈ C i → i = cell x) →
      (∀ j, T x ∈ C j → j = cell (T x)) → MapsTo T (P x) (P (T x))) →
    let time : α → ℕ∞ := fun x => sInf ((fun n : ℕ => (n : ℕ∞)) ''
      {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] x ∉ C (cell x) ∧
        T^[n] x ∈ C (cell x)})
    let regular : α → Prop := fun x =>
      ∀ (n : ℕ) (i : Fin k), T^[n] x ∈ C i → i = cell (T^[n] x)
    (∀ᵐ x ∂μ, time x < ⊤ ↔ ∃ m : ℕ, 0 < m ∧ T^[m] x ∉ C (cell x)) ∧
    (∀ x y, regular x → regular y → y ∈ P x → time y = time x) := by
  sorry

end OMA.S_mo_16110
