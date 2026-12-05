import Mathlib

namespace OMA.S_oeis_a385525

open scoped BigOperators

abbrev Vector (d : ℕ) := Fin d → ℤ

/-- Lattice congruence of directions allows coordinate permutations
and independent coordinate reflections. -/
def Congruent {d : ℕ} (u v : Vector d) : Prop :=
  ∃ s : Equiv.Perm (Fin d), ∀ j, (u j).natAbs = (v (s j)).natAbs

/-- Each step uses all dimensions and has no interior lattice point.
The displacement vectors sum to zero and have a common integer length. -/
def HasWalk (d m side : ℕ) : Prop :=
  0 < m ∧ 0 < side ∧ ∃ edges : Fin m → Vector d,
    (∀ i, (∀ j, edges i j ≠ 0) ∧
      Finset.univ.gcd (fun j => (edges i j).natAbs) = 1 ∧
      (∑ j : Fin d, (edges i j)^2) = (side : ℤ)^2) ∧
    (∀ j, (∑ i : Fin m, edges i j) = 0) ∧
    ∀ i j, i ≠ j → ¬ Congruent (edges i) (edges j)

/-- In each dimension at least three the minimum total length is
attained by a walk of three or four segments.
Source: https://oeis.org/A385525 -/
theorem main :
    ∀ d : ℕ, 3 ≤ d → ∃ m side : ℕ, (m = 3 ∨ m = 4) ∧
      HasWalk d m side ∧
      IsLeast {L : ℕ | ∃ a b : ℕ, HasWalk d a b ∧ L = a * b} (m * side) := by
  sorry

end OMA.S_oeis_a385525
