import FormalConjectures.ErdosProblems.«554»

/-!
# Erdős Problem 554 (`C₅` vs `K₃`): an integer core for `R_k(C₅) / R_k(K₃) → 0`

The target is a real limit of a quotient of multicolour Ramsey numbers. `H2` is the integer
core: for every `M` there is `K` such that every `k ≥ K` has `R_k(K₃) > 0` and
`M · R_k(C₅) ≤ R_k(K₃)`. `H1` is the bridge: the quotient is nonnegative and eventually at most
`1/M`; taking `M > 1/ε` gives convergence to `0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1

open Filter SimpleGraph
open scoped Topology

/-- Bridge: eventual integer bounds `M · R_k(C₅) ≤ R_k(K₃)` for every `M` give the limit `0`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) ∧
      M * SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) ≤
        SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3))) →
    Tendsto (fun k : ℕ ↦ (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) /
      (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0)

/-- Integer core: eventually `R_k(K₃) ≥ M · R_k(C₅) > 0`-scaled, for every `M`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) ∧
    M * SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) ≤
      SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3))

theorem main : H1 → H2 → type_of% @Erdos554.erdos_554.variants.n_eq_two := fun h1 h2 => h1 h2

end OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1
