import Mathlib
/-! # Lattice points near a curve
https://mathoverflow.net/questions/229298

Negative answer to the proposed uniform estimate: even among parabolas
`y = a*x^2` (irreducible degree two), in the square of side N, no constant
works for the degree-two Bombieri–Pila exponent 1/2 + ε at ε = 1/4.
The radii used here are 1/N. The integral is Euclidean graph arc length.
-/
namespace OMA.S_mo_229298
open MeasureTheory
noncomputable def length (a : ℝ) (N : ℕ) : ℝ := ∫ x in (0:ℝ)..(N:ℝ), Real.sqrt (1 + (2*a*x)^2)
theorem main : ∀ C : ℝ, 0 < C → ∀ M : ℕ, ∃ N : ℕ, N > M ∧ 0 < N ∧ ∃ a : ℝ, 0 < a ∧ a*(N:ℝ)^2 ≤ N ∧ ∃ S : Finset (ℤ × ℤ), (∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ (N:ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N:ℤ) ∧ ∃ x ∈ Set.Icc (0:ℝ) (N:ℝ), ((p.1:ℝ)-x)^2 + ((p.2:ℝ)-a*x^2)^2 ≤ (1/(N:ℝ))^2) ∧ C*((N:ℝ)^(3/4:ℝ) + length a N / N) < S.card := by sorry
end OMA.S_mo_229298
