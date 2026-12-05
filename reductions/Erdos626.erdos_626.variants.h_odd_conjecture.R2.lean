import FormalConjectures.ErdosProblems.«626»

/-!
# Erdős Problem 626 (odd `m`): an integer core for `log h(m, n) / log n → 2/(m+1)`

`H2` is the integer core: for odd `m` and every `k ≥ 1`, for all large `n`,
`n^{2k} ≤ h(m,n)^{k(m+1)} · n^{m+1}` and `h(m,n)^{k(m+1)} ≤ n^{2k+m+1}`. `H1` is the bridge:
taking logarithms (the first bound forces `h ≥ 1`) and dividing by `k(m+1) log n > 0` gives
`2/(m+1) - 1/k ≤ log h / log n ≤ 2/(m+1) + 1/k`, and `k` is chosen with `1/k < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2

open Filter
open scoped Topology

/-- Bridge: two-sided integer power bounds give the logarithmic limit. -/
def H1 : Prop :=
  (∀ m : ℕ, Odd m → ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
      n ^ (2 * k) ≤ Erdos626.h m n ^ (k * (m + 1)) * n ^ (m + 1) ∧
      Erdos626.h m n ^ (k * (m + 1)) ≤ n ^ (2 * k + (m + 1))) →
    ∀ m : ℕ, Odd m → Tendsto (fun n : ℕ ↦ Real.log (Erdos626.h m n : ℝ) / Real.log n) atTop
      (𝓝 (2 / ((m : ℝ) + 1)))

/-- Integer core: `n^{2k} ≤ h^{k(m+1)} n^{m+1}` and `h^{k(m+1)} ≤ n^{2k+m+1}` for large `n`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
    n ^ (2 * k) ≤ Erdos626.h m n ^ (k * (m + 1)) * n ^ (m + 1) ∧
    Erdos626.h m n ^ (k * (m + 1)) ≤ n ^ (2 * k + (m + 1))

theorem main : H1 → H2 → type_of% @Erdos626.erdos_626.variants.h_odd_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2
