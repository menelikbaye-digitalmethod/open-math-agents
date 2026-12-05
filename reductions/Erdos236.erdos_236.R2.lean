import FormalConjectures.ErdosProblems.«236»

/-!
# Erdős Problem 236: an integer core for `f(n) = o(log n)` with the binary logarithm

`H2` is the integer core: for every natural `M`, for all large `n`, `M · f(n) ≤ ⌊log₂ n⌋`.
`H1` is the bridge: `⌊log₂ n⌋ log 2 ≤ log n` and `log 2 > 1/2` give `⌊log₂ n⌋ ≤ 2 log n`; for
`c > 0` apply the core with `M = 2(m+1)`, `1/(m+1) < c`, to get `f(n) ≤ log n/(m+1) ≤ c log n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos236_erdos_236_R2

open Filter Asymptotics

/-- Bridge: `M f(n) ≤ ⌊log₂ n⌋` eventually for every `M` gives `f(n) = o(log n)`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * Erdos236.f n ≤ Nat.log 2 n) →
    (fun n => (Erdos236.f n : ℝ)) =o[atTop] (fun n => Real.log (n : ℝ))

/-- Integer core: for every `M`, eventually `M · f(n) ≤ ⌊log₂ n⌋`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * Erdos236.f n ≤ Nat.log 2 n

theorem main : H1 → H2 → type_of% @Erdos236.erdos_236 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos236_erdos_236_R2
