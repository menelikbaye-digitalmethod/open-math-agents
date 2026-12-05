import Mathlib
/-! # Ancient Heat equation and Liouville's theorem
https://mathoverflow.net/questions/357311
-/
namespace OMA.S_mo_357311
open Set
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def lap {n : ℕ} (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i : Fin n, let e := EuclideanSpace.single i (1 : ℝ); (fderiv ℝ (fderiv ℝ f) x e) e

def Heat {n : ℕ} (I : Set ℝ) (u : ℝ → Space n → ℝ) : Prop :=
  ∀ t ∈ I, ContDiff ℝ 2 (u t) ∧ ∀ x, HasDerivWithinAt (fun r => u r x) (lap (u t) x) I t

/-- The given forward gradient estimate, with an arbitrary upper bound for the initial norm. -/
def ForwardEstimate (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ v : ℝ → Space n → ℝ,
    Heat (Icc 0 T) v → (∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ B) →
    ∀ M : ℝ, (∀ x, |v 0 x| ≤ M) → ∀ x, ‖fderiv ℝ (v T) x‖ ≤ C * M / Real.sqrt T

theorem main : ∀ (n : ℕ), 0 < n → ForwardEstimate n → ∀ u : ℝ → Space n → ℝ,
    Heat (Iic 0) u → (∃ M : ℝ, ∀ t ≤ 0, ∀ x, |u t x| ≤ M) →
    ∃ c : ℝ, ∀ t ≤ 0, ∀ x, u t x = c := by sorry
end OMA.S_mo_357311
