import Mathlib

/-! # Meritocratic pyramid schemes
https://mathoverflow.net/questions/416571

Characterization across all positive nonincreasing distance schedules on a finite tree: some schedule favors the junior exactly when some radius contains more purchasers below the junior than below the senior. A schedule is parametrized by its successive drops: the distance-k payment is b plus the sum of drops at radii r ≥ k. On a finite tree this represents every positive nonincreasing schedule (take b to be its final value). Each ball includes its center's own purchase.
-/
namespace OMA.S_mo_416571

def subtree (T : Finset (List ℕ)) (a : List ℕ) := T.filter (fun x => a <+: x)
def ball (T : Finset (List ℕ)) (a : List ℕ) (r : ℕ) := (subtree T a).filter (fun x => x.length ≤ a.length + r)
noncomputable def pay (T : Finset (List ℕ)) (a : List ℕ) (b : ℝ) (R : Finset ℕ) (w : ℕ → ℝ) := b * (subtree T a).card + ∑ r ∈ R, w r * (ball T a r).card

theorem main : ∀ (T : Finset (List ℕ)), [] ∈ T → (∀ x ∈ T, ∀ a, a <+: x → a ∈ T) → ∀ a ∈ T, ∀ d ∈ T, a <+: d → a ≠ d →
    ((∃ (b : ℝ) (R : Finset ℕ) (w : ℕ → ℝ), 0 < b ∧ (∀ r, 0 ≤ w r) ∧ pay T a b R w < pay T d b R w) ↔ ∃ r, (ball T a r).card < (ball T d r).card) := by sorry
end OMA.S_mo_416571
