import Mathlib

/-!
# Classification of post-critically finite monic integer quadratics

Vefa Goksel, *Markov Processes and Some PCF Quadratic Polynomials*,
Section 1, the classification of the integral post-critically finite family.
https://arxiv.org/abs/1809.09461

A monic quadratic with integer coefficients has finite critical orbit
exactly when an integer translation conjugates it to one of the maps
x ↦ x², x ↦ x² − 1, or x ↦ x² − 2. Including the critical point
itself in the orbit does not affect finiteness.
-/

open scoped Function

namespace OMA.S_arxiv_1809_09461

def quadratic (b d : ℤ) (x : ℚ) : ℚ := x ^ 2 + b * x + d

theorem main : ∀ b d : ℤ,
    (Set.range (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2))).Finite ↔
      ∃ a c : ℤ, (c = 0 ∨ c = -1 ∨ c = -2) ∧
        ∀ x : ℚ, quadratic b d (x - a) + a = x ^ 2 + c := by
  sorry

end OMA.S_arxiv_1809_09461
