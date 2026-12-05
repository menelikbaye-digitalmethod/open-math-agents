import Mathlib

/-!
# Asymptotics of a quadratic ODE on a simplex

Source: https://mathoverflow.net/questions/485056
Credit: @matteson

The source first asks an open-ended question about general affine functions,
then explicitly conjectures convergence for the displayed three-dimensional
system. This file states that concrete conjecture, with exactly the displayed
coefficients, every initial point in the simplex with strictly positive speed,
and limit (1/4,1/4,1/4). It does not assert convergence for arbitrary affine data.

Forward solutions are defined on [0,∞); `HasDerivWithinAt` at zero is the right
initial derivative. The arbitrary values of a representative at negative times
play no role. Global forward existence is included in the interpretation that
the system always runs into the proposed equilibrium. No assumption that the
trajectory stays away from the zero-speed equilibria is added.
-/

namespace OMA.S_mo_485056

open Filter Topology

abbrev State := Fin 3 → ℝ

def simplex : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def speed (x : State) : ℝ := 3 * x 0 + 2 * x 1 + x 2 - 1

def affineField (x : State) : State :=
  ![x 1 - x 0, x 2 + x 0 - 2 * x 1, 1 - x 0 - 3 * x 2]

def vectorField (x : State) : State := speed x • affineField x

def IsForwardSolution (x₀ : State) (x : ℝ → State) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt x (vectorField (x t)) (Set.Ici 0) t

theorem main : ∀ x₀ : State, x₀ ∈ simplex → 0 < speed x₀ →
    (∃ x : ℝ → State, IsForwardSolution x₀ x) ∧
    ∀ x : ℝ → State, IsForwardSolution x₀ x →
      Tendsto x atTop (𝓝 (fun _ : Fin 3 => (1 : ℝ) / 4)) := by
  sorry

end OMA.S_mo_485056
