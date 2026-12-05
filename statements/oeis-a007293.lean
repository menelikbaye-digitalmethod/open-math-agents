import Mathlib

/-!
# OEIS A007293

Source: https://oeis.org/A007293
Credit: @SenhorVazquez

Broadhurst's predicted dimensions for unframed chord diagrams are the Euler
transform in equation (2) of the primitive counts predicted by equation (31).
https://arxiv.org/abs/q-alg/9709031
-/

namespace OMA.S_oeis_a007293

open scoped BigOperators

/-- A chord is named by a label that occurs twice around the oriented circle. -/
def ValidWord {n : ℕ} (word : List (Fin n)) : Prop :=
  ∀ chord : Fin n, word.count chord = 2

abbrev ChordWord (n : ℕ) := {word : List (Fin n) // ValidWord word}

abbrev DiagramModule (n : ℕ) := ChordWord n →₀ ℚ

/-- In the relations below, validity of one word ensures validity of every word
in that relation, since rotations and endpoint moves preserve multiplicities. -/
noncomputable def basisWord {n : ℕ} (word : List (Fin n)) : DiagramModule n := by
  classical
  exact if h : ValidWord word then Finsupp.single ⟨word, h⟩ 1 else 0

/-- Rotation and relabelling identify presentations of the same diagram.
The one-term relation kills a chord with consecutive endpoints. For the
four-term relation, move one endpoint of the second chord past each of the
two endpoints of the fixed chord in turn. -/
noncomputable def diagramRelations (n : ℕ) : Set (DiagramModule n) :=
  {relation |
    (∃ left right : List (Fin n), ValidWord (left ++ right) ∧
      relation = basisWord (left ++ right) - basisWord (right ++ left)) ∨
    (∃ (word : ChordWord n) (rename : Equiv.Perm (Fin n)),
      relation = basisWord word.val - basisWord (word.val.map rename)) ∨
    (∃ (left right : List (Fin n)) (chord : Fin n),
      ValidWord (left ++ [chord, chord] ++ right) ∧
      relation = basisWord (left ++ [chord, chord] ++ right)) ∨
    (∃ (left middle right : List (Fin n)) (fixed moved : Fin n),
      fixed ≠ moved ∧ ValidWord (left ++ [moved, fixed] ++ middle ++ [fixed] ++ right) ∧
      relation =
        basisWord (left ++ [moved, fixed] ++ middle ++ [fixed] ++ right) -
        basisWord (left ++ [fixed, moved] ++ middle ++ [fixed] ++ right) +
        basisWord (left ++ [fixed] ++ middle ++ [moved, fixed] ++ right) -
        basisWord (left ++ [fixed] ++ middle ++ [fixed, moved] ++ right))}

/-- Weight systems are linear functionals on diagrams modulo the relations. -/
abbrev WeightSystems (n : ℕ) :=
  Module.Dual ℚ (DiagramModule n ⧸ Submodule.span ℚ (diagramRelations n))

/-- Equation (31), whose coefficient in positive degree m predicts P_m minus one. -/
noncomputable def primitiveExcess : PowerSeries ℚ :=
  let x : PowerSeries ℚ := PowerSeries.X
  (x ^ 4 - x ^ 8 - x ^ 10 - x ^ 12 - x ^ 17) *
    ((1 - x) * (1 - x ^ 2) * (1 - x ^ 3) * (1 - x ^ 6) * (1 - x - x ^ 4))⁻¹

/-- For a coefficient in degree n, factors of the Euler product above n do
not contribute. The unframed product in equation (2) starts in degree two. -/
noncomputable def predictedCoefficient (primitiveCount : ℕ → ℕ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 2 n,
      ((1 : PowerSeries ℚ) - PowerSeries.X ^ m)⁻¹ ^ primitiveCount m)

theorem main :
    ∃ primitiveCount : ℕ → ℕ,
      (∀ m : ℕ, 1 ≤ m → (primitiveCount m : ℚ) = 1 + PowerSeries.coeff m primitiveExcess) ∧
      ∀ n : ℕ, (Module.finrank ℚ (WeightSystems n) : ℚ) =
        predictedCoefficient primitiveCount n := by
  sorry

end OMA.S_oeis_a007293
