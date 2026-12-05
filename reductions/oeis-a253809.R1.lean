import OMAStatements.S_oeis_a253809
import Mathlib

open OMA.S_oeis_a253809

namespace OMA.R_oeis_a253809_R1

/-- Casos acotados: unicidad de `(x, y)` para el miembro maximo `z` con `z <= 25`.
Este es el tramo finito de la conjetura de unicidad de Markoff (Frobenius),
verificable por computo exhaustivo sobre `x, y, x', y' <= 25`. -/
def H1 : Prop :=
  ∀ x y x' y' z : ℕ, z ≤ 25 → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z →
    x = x' ∧ y = y'

/-- Caso general restante: unicidad de `(x, y)` sujeta al mismo `z` cuando `25 < z`.
Es el corazon abierto de la conjetura de unicidad de Markoff. -/
def H2 : Prop :=
  ∀ x y x' y' z : ℕ, 25 < z → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z →
    x = x' ∧ y = y'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253809.main := by
  intro h1 h2 x y x' y' z hxz hx'z
  by_cases h : z ≤ 25
  · exact h1 x y x' y' z h hxz hx'z
  · exact h2 x y x' y' z (by omega) hxz hx'z

end OMA.R_oeis_a253809_R1
