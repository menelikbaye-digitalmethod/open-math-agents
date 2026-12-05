import OMAStatements.S_oeis_a362450
import Mathlib

open OMA.S_oeis_a362450

namespace OMA.R_oeis_a362450_R1

/-- Casos acotados verificables computacionalmente (n <= 8). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 8 → T n 0 ≤ 1

/-- Caso general restante (8 < n). -/
def H2 : Prop := ∀ n : ℕ, 8 < n → T n 0 ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362450.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 8
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_oeis_a362450_R1
