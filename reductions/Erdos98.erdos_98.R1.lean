import FormalConjectures.ErdosProblems.«98»

/-!
# Erdős Problem 98: an integer core for `h(n) / n → ∞`

The target asks that `h(n) / n → ∞` over the reals. `H2` is the integer core: for every
natural `K`, eventually `K * n ≤ h(n)`. `H1` is the bridge: given a real bound `b`, take `K = ⌈b⌉`;
then `b ≤ K ≤ h(n) / n` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos98_erdos_98_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `K * n ≤ h(n)` for every `K` give `h(n) / n → ∞`. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ≤ Erdos98.h n) →
    Tendsto (fun n : ℕ ↦ ((Erdos98.h n : ℕ) : ℝ) / (n : ℝ)) atTop atTop

/-- Integer core: for every `K`, eventually `K * n ≤ h(n)`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ≤ Erdos98.h n

theorem main : H1 → H2 → type_of% @Erdos98.erdos_98 := fun h1 h2 => h1 h2

end OMA.R_Erdos98_erdos_98_R1
