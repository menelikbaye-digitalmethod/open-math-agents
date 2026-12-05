import FormalConjectures.ErdosProblems.«82»

/-!
# Erdős Problem 82: an integer core for `F(n) / log n → ∞` with the binary logarithm

`H2` is the integer core: for every natural `M`, for all large `n`, `M (⌊log₂ n⌋ + 1) ≤ F(n)`.
`H1` is the bridge: `n < 2^{⌊log₂ n⌋+1}` gives `log n < (⌊log₂ n⌋ + 1) log 2 ≤ ⌊log₂ n⌋ + 1`, so
`F(n) ≥ M log n`, i.e. `F(n)/log n ≥ M` once `log n > 0`; `M = ⌈b⌉` handles any bound `b`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos82_erdos_82_R2

open SimpleGraph Filter

/-- Bridge: `M(⌊log₂ n⌋+1) ≤ F(n)` eventually for every `M` gives `F(n)/log n → ∞`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * (Nat.log 2 n + 1) ≤ Erdos82.F n) →
    Tendsto (fun n => Erdos82.F n / Real.log n) atTop atTop

/-- Integer core: for every `M`, eventually `M (⌊log₂ n⌋ + 1) ≤ F(n)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * (Nat.log 2 n + 1) ≤ Erdos82.F n

theorem main : H1 → H2 → type_of% @Erdos82.erdos_82 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos82_erdos_82_R2
