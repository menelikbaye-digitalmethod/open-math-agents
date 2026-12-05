import FormalConjectures.ErdosProblems.«853»

/-!
# Erdős Problem 853 (ii): an integer core for `r(n) / log n → ∞`

The target asks that `r(n) / log n → ∞` over the reals. `H2` is the integer core: for every `K`,
eventually `n ^ K ≤ 2 ^ r(n)`. `H1` is the bridge: taking logarithms, `K log n ≤ r(n) log 2 ≤ r(n)`,
so `r(n) / log n ≥ K` eventually, for every `K`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos853_erdos_853_parts_ii_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `n ^ K ≤ 2 ^ r(n)` for every `K` give `r(n) / log n → ∞`. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ K ≤ 2 ^ Erdos853.r n) →
    atTop.Tendsto (fun n ↦ (Erdos853.r n : ℝ) / Real.log n) atTop

/-- Integer core: for every `K`, eventually `n ^ K ≤ 2 ^ r(n)`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ K ≤ 2 ^ Erdos853.r n

theorem main : H1 → H2 → type_of% @Erdos853.erdos_853.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos853_erdos_853_parts_ii_R2
