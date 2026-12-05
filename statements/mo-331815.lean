import Mathlib

/-!
# Exactly Counting the Number of Lattice Points in an n-Dimensional Sphere

Source: https://mathoverflow.net/questions/331815

Count ordered signed lattice points in the closed ball, including the origin.
For real radius R ≥ 0, the integral squared norm permits the cutoff floor(R²).
The recurrence uses a table indexed by the dimension and squared cutoff.
Thus only integer square roots, subtraction, and addition are needed.
-/

namespace OMA.S_mo_331815

open scoped BigOperators

def latticeBall (n m : ℕ) :=
  {x : Fin n → ℤ // (∑ i, (x i).natAbs ^ 2) ≤ m}

def radiusCoords (m : ℕ) : Finset ℤ :=
  (Finset.range (2 * m.sqrt + 1)).map
    ⟨fun i : ℕ => (i : ℤ) - m.sqrt, fun i j h => by simpa using h⟩

def ballCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, m =>
    ∑ a ∈ radiusCoords m, ballCount n (m - a.natAbs ^ 2)

theorem main : ∀ (n m : ℕ),
    Nonempty (Fintype (latticeBall n m)) ∧ Nat.card (latticeBall n m) = ballCount n m := by
  sorry

end OMA.S_mo_331815
