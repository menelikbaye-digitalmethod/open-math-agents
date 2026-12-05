import Mathlib

/-!
# Are semilinear sets piecewise periodic?

Source: https://mathoverflow.net/questions/442142
Credit: @davidNbreslauer

This states the single-cone strengthening asked for in the question. Each
piece is the lattice trace of a translated closed cone. Its pattern consists
of lattice points in the translated half-open cell, so each pattern point
already includes the apex. An empty list of rays permits singleton pieces,
and an empty pattern permits a piece disjoint from the set. The source
indexes the rays from 0 through n. A shorter family can be padded with
zero vectors without changing the cone, cell, or periodic set.
-/

namespace OMA.S_mo_442142

open scoped BigOperators

/-- The generators are shared by the cone, its cell, and the periodic set. -/
structure ConePiece (n : ℕ) where
  apex : Fin n → ℕ
  numRays : ℕ
  numRays_le : numRays ≤ n + 1
  ray : Fin numRays → Fin n → ℕ
  pattern : Finset (Fin n → ℕ)

/-- Taking the coefficient set to be [0,∞) gives the cone's lattice points.
Taking it to be [0,1) gives the lattice points of its half-open cell. -/
def ConePiece.region {n : ℕ} (P : ConePiece n) (coefficients : Set ℝ) :
    Set (Fin n → ℕ) :=
  {x | ∃ r : Fin P.numRays → ℝ, (∀ j, r j ∈ coefficients) ∧
    ∀ i, (x i : ℝ) = (P.apex i : ℝ) + ∑ j, r j * (P.ray j i : ℝ)}

/-- Translate each pattern point by every natural combination of the rays. -/
def ConePiece.periodicSet {n : ℕ} (P : ConePiece n) : Set (Fin n → ℕ) :=
  {x | ∃ a ∈ P.pattern, ∃ k : Fin P.numRays → ℕ,
    ∀ i, x i = a i + ∑ j, k j * P.ray j i}

theorem main :
    ∀ (n : ℕ) (X : Set (Fin n → ℕ)), IsSemilinearSet X ↔
      ∃ (m : ℕ) (P : Fin m → ConePiece n),
        (∀ x : Fin n → ℕ, ∃! i : Fin m, x ∈ (P i).region (Set.Ici 0)) ∧
        ∀ i : Fin m,
          (∀ a ∈ (P i).pattern, a ∈ (P i).region (Set.Ico 0 1)) ∧
          X ∩ (P i).region (Set.Ici 0) = (P i).periodicSet := by
  sorry

end OMA.S_mo_442142
