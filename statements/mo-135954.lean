import Mathlib

/-! # Differential Equations vs Difference Equations
https://mathoverflow.net/questions/135954

For a first-order ODE and its standard unit forward-difference analogue,
exact correspondence by integer sampling fails in both directions.
-/
namespace OMA.S_mo_135954

def ContinuousSol (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt y (F t (y t)) t

def DiscreteSol (F : ℝ → ℝ → ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ n, u (n+1) - u n = F n (u n)

theorem main : ∃ F : ℝ → ℝ → ℝ,
    (∃ y, ContinuousSol F y ∧ ¬ DiscreteSol F (fun n => y n)) ∧
    (∃ u, DiscreteSol F u ∧ ¬ ∃ y, ContinuousSol F y ∧ ∀ n : ℕ, y n = u n) := by sorry
end OMA.S_mo_135954
