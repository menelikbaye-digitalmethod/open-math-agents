import Mathlib

/-!
# Can one always find sparse solutions to an ℓ¹-minimization problem?

Source: https://mathoverflow.net/questions/182813

The question: for A ∈ ℝ^{m × N} and b ∈ ℝ^m with m < N, does the problem
  minimise ‖x‖₁ subject to A x = b
admit an m-sparse solution in general? (The title asks whether one can always find
a sparse solution; the question contrasts this with a known theorem saying that a
unique solution is m-sparse.)

Formalisation notes.
* Reading: existence. Whenever the constraint A x = b can be met, some minimiser of
  ‖x‖₁ = ∑ |xᵢ| over {x | A x = b} has at most m nonzero entries. The statement asks
  for such a minimiser outright, so it also contains the existence of a minimiser.
  It does not claim that every minimiser is m-sparse (that is false: A = [1 1],
  b = 3 has the minimiser (3/2, 3/2)).
* The feasibility hypothesis is the tacit assumption of the question: when A x = b
  has no solution the optimisation problem has no solution at all.
* A is a real `Matrix (Fin m) (Fin N) ℝ`, A x is `A *ᵥ x`, and m-sparse means that
  the set of indices i with x i ≠ 0 has at most m elements.
-/

namespace OMA.S_mo_182813

open Matrix

theorem main : ∀ (m N : ℕ), m < N → ∀ (A : Matrix (Fin m) (Fin N) ℝ) (b : Fin m → ℝ),
    (∃ x : Fin N → ℝ, A *ᵥ x = b) →
      ∃ x : Fin N → ℝ, A *ᵥ x = b ∧
        (∀ z : Fin N → ℝ, A *ᵥ z = b → ∑ i, |x i| ≤ ∑ i, |z i|) ∧
        (Finset.univ.filter (fun i => x i ≠ 0)).card ≤ m := by
  sorry

end OMA.S_mo_182813
