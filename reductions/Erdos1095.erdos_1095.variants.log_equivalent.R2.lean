import FormalConjectures.ErdosProblems.«1095»

/-!
# Erdős Problem 1095 (log-equivalent form): an integer core for `log g(k) ≍ k / log k`

The target is a real `IsTheta` statement with `Real.log`. `H2` is the integer core with binary
integer logarithms `L(m) = ⌊log₂ m⌋`: a natural `C` and threshold `K` with
`(L(g k) + 1)(L(k) + 1) ≤ C k` and `k ≤ C · L(g k) · L(k)` for all `k ≥ K`. `H1` is the bridge:
`L(m) log 2 ≤ log m < (L(m)+1) log 2` with `1/2 < log 2 < 1` gives
`log g(k) · log k ≤ C k` and `k ≤ 4C log g(k) · log k`, i.e. both `IsBigO` directions.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2

open Real Filter
open scoped Asymptotics Topology

/-- Bridge: two-sided integer-logarithm bounds give `log g(k) =Θ k / log k`. -/
def H1 : Prop :=
  (∃ C K : ℕ, ∀ k ≥ K,
      (Nat.log 2 (Erdos1095.g k) + 1) * (Nat.log 2 k + 1) ≤ C * k ∧
      k ≤ C * Nat.log 2 (Erdos1095.g k) * Nat.log 2 k) →
    (fun k ↦ Real.log (Erdos1095.g k)) =Θ[atTop] (fun k ↦ (k : ℝ) / Real.log k)

/-- Integer core: `⌊log₂ g(k)⌋ · ⌊log₂ k⌋ ≍ k`. -/
def H2 : Prop :=
  ∃ C K : ℕ, ∀ k ≥ K,
    (Nat.log 2 (Erdos1095.g k) + 1) * (Nat.log 2 k + 1) ≤ C * k ∧
    k ≤ C * Nat.log 2 (Erdos1095.g k) * Nat.log 2 k

theorem main : H1 → H2 → type_of% @Erdos1095.erdos_1095.variants.log_equivalent :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2
