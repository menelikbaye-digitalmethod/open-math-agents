import OMAStatements.S_oeis_a294652
import Mathlib

open OMA.S_oeis_a294652

namespace OMA.R_oeis_a294652_R1

/-- Tramo finito de la conjetura A294652: para `446 < k <= 460` se tiene
`digsum (4 ^ k - 1) < 3 * k`. Son 14 casos, cada uno con un unico valor
decimal de `4 ^ k - 1` (302 cifras), verificables por computo directo. -/
def H1 : Prop := ∀ k : ℕ, 446 < k → k ≤ 460 → digsum (4 ^ k - 1) < 3 * k

/-- Caso general restante: `digsum (4 ^ k - 1) < 3 * k` para todo `460 < k`.
Es el corazon abierto de la conjetura, ya que el tamano de `4 ^ k - 1` crece
sin cota y no se conoce un control de la distribucion de sus cifras. -/
def H2 : Prop := ∀ k : ℕ, 460 < k → digsum (4 ^ k - 1) < 3 * k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294652.main := by
  intro h1 h2 k hk
  by_cases h : k ≤ 460
  · exact h1 k hk h
  · exact h2 k (by omega)

end OMA.R_oeis_a294652_R1
