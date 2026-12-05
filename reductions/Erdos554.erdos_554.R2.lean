import FormalConjectures.ErdosProblems.«554»

/-!
# Erdős Problem 554: an integer core for `R_k(C_{2n+1}) / R_k(K₃) → 0`

The target is a real limit of a quotient of multicolour Ramsey numbers, for every `n ≥ 2`.
`H2` is the integer core: for every `n ≥ 2` and every `M` there is `K` such that every `k ≥ K`
has `R_k(K₃) > 0` and `M · R_k(C_{2n+1}) ≤ R_k(K₃)`. `H1` is the bridge: the quotient is
nonnegative and eventually at most `1/M`; taking `M > 1/ε` gives convergence to `0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos554_erdos_554_R2

open Filter SimpleGraph
open scoped Topology

/-- Bridge: eventual integer bounds `M · R_k(C_{2n+1}) ≤ R_k(K₃)` for every `M` give the limit `0`. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K,
      0 < SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) ∧
      M * SimpleGraph.multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤
        SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3))) →
    ∀ (n : ℕ) (_ : 2 ≤ n),
      Tendsto (fun k : ℕ ↦ (SimpleGraph.multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) /
        (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0)

/-- Integer core: eventually `R_k(K₃) ≥ M · R_k(C_{2n+1})` (and `R_k(K₃) > 0`), for every `M`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    0 < SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) ∧
    M * SimpleGraph.multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤
      SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3))

theorem main : H1 → H2 → type_of% @Erdos554.erdos_554 := fun h1 h2 => h1 h2

end OMA.R_Erdos554_erdos_554_R2
