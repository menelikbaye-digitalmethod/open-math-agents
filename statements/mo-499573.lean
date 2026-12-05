import Mathlib

/-!
# Limit cycles for vector fields with real Jacobian spectrum

Source: https://mathoverflow.net/questions/499573
Credit: @dzako

The question asks for an example in some dimension at least three. A limit
cycle is a nonconstant periodic orbit isolated among periodic orbits: some
open neighborhood contains no points of other nonconstant periodic orbits.
Splitting of the Jacobian's characteristic polynomial over the reals means
that all its complex eigenvalues are real.
-/

open scoped ContDiff

namespace OMA.S_mo_499573

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable def jacobian {n : ℕ} (F : Space n → Space n) (x : Space n) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  deriv (fun t : ℝ => F (x + Pi.single j t) i) 0

def IsPeriodicTrajectory {n : ℕ} (F : Space n → Space n) (γ : ℝ → Space n) : Prop :=
  (∀ t i, HasDerivAt (fun s => γ s i) (F (γ t) i) t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ ∃ s t, γ s ≠ γ t

def HasLimitCycle {n : ℕ} (F : Space n → Space n) : Prop :=
  ∃ γ, IsPeriodicTrajectory F γ ∧ ∃ U : Set (Space n),
    IsOpen U ∧ Set.range γ ⊆ U ∧
    ∀ η, IsPeriodicTrajectory F η → ∀ t, η t ∈ U → η t ∈ Set.range γ

theorem main :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ F : Space n → Space n,
      ContDiff ℝ ∞ F ∧ (∀ x, (jacobian F x).charpoly.Splits) ∧ HasLimitCycle F := by
  sorry

end OMA.S_mo_499573
