import Mathlib

/-!
# Convergence rate for products of stochastic matrices

Source: https://mathoverflow.net/questions/119025
Credit: @futurum-dev

In the iteration x(t+1) = A(t+1)x(t), each matrix is primitive and row stochastic.
Can one bound the rate of convergence to a constant vector as a function of the
minimum of the individual second eigenvalues? Time zero below is the initial time.

`main` states the negative answer. Even allowing an implicit constant for each
trajectory and coordinate, no decaying rate depending on that minimum suffices.
The second eigenvalue is measured by modulus. The counterexample already has
two distinct positive real eigenvalues at every step.
-/

namespace OMA.S_mo_119025

open Filter Matrix Polynomial
open scoped Topology Asymptotics

/-- Remove one copy of the Perron root and take the largest remaining root modulus. -/
def SecondModulus {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) : Prop :=
  ∃ q : ℂ[X], A.charpoly.map (algebraMap ℝ ℂ) = (X - 1) * q ∧
    IsGreatest {r : ℝ | ∃ z : ℂ, q.IsRoot z ∧ ‖z‖ = r} s

theorem main :
    ¬ ∃ rate : ℝ → ℕ → ℝ,
      (∀ r ∈ Set.Ico (0 : ℝ) 1, Tendsto (rate r) atTop (𝓝 0)) ∧
      ∀ (m : ℕ) (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (x : ℕ → Fin m → ℝ)
        (s : ℕ → ℝ) (r : ℝ),
        (∀ t, A t ∈ rowStochastic ℝ (Fin m)) →
        (∀ t, ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (A t ^ k) i j) →
        (∀ t, SecondModulus (A t) (s t) ∧ s t < 1) →
        IsLeast (Set.range s) r →
        (∀ t, x (t + 1) = A t *ᵥ x t) →
        ∃ c : ℝ, ∀ i, (fun t => x t i - c) =O[atTop] (rate r) := by
  sorry

end OMA.S_mo_119025
