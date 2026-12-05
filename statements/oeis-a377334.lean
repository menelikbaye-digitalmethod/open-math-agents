import Mathlib

namespace OMA.S_oeis_a377334

abbrev Cell := Fin 3 → ℤ

def FaceAdjacent (p q : Cell) : Prop :=
  ∃ i : Fin 3, |p i - q i| = 1 ∧ ∀ j, j ≠ i → p j = q j

def FaceConnected (cells : Finset Cell) : Prop :=
  cells.Nonempty ∧ ∀ p ∈ cells, ∀ q ∈ cells,
    Relation.ReflTransGen (fun a b => a ∈ cells ∧ b ∈ cells ∧ FaceAdjacent a b) p q

/-- The cell centres are integral with the centre of the signed coordinate
permutation group at the origin. The cell at the origin is optional. -/
def FullySymmetric (cells : Finset Cell) : Prop :=
  ∀ p ∈ cells, ∀ (σ : Equiv.Perm (Fin 3)) (negate : Fin 3 → Bool),
    (fun i => if negate i then -p (σ i) else p (σ i)) ∈ cells

/-- A377334. With the symmetry centre fixed at the origin, every translation
class counted here has one representative. A rotation or reflection of
that representative is the same set by full symmetry. -/
noncomputable def polycubeCount (n : ℕ) : ℕ :=
  {cells : Finset Cell | cells.card = n ∧ FaceConnected cells ∧ FullySymmetric cells}.ncard

/-- The pattern of strict increases conjectured in A377334.
Source: https://oeis.org/A377334 -/
theorem main :
    ∀ n : ℕ, 62 ≤ n → (polycubeCount (n - 1) < polycubeCount n ↔ 6 ∣ n) := by
  sorry

end OMA.S_oeis_a377334
