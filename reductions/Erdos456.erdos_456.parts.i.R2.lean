import FormalConjectures.ErdosProblems.«456»

/-!
# Erdős Problem 456 (i): an integer core for "`m_n < p_n` for almost all `n`"

With `c(N) = #{n < N : m_n < p_n}`, the target is `c(N)/N → 1`. `H2` is the integer core: for
every natural `M`, for all large `N`, `M N ≤ M c(N) + N` (i.e. `M (N - c(N)) ≤ N`). `H1` is the
bridge: `c(N) ≤ N`, so `|c(N)/N - 1| = (N - c(N))/N ≤ 1/M` eventually, and `M` is chosen with
`1/M < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos456_erdos_456_parts_i_R2

open Nat Filter
open scoped Topology Asymptotics Classical

/-- Bridge: `M (N - c(N)) ≤ N` eventually for every `M` gives `c(N)/N → 1`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      M * N ≤ M * count (fun n ↦ Erdos456.m n < Erdos456.p n) N + N) →
    Tendsto (fun N ↦ (count (fun n ↦ Erdos456.m n < Erdos456.p n) N : ℝ) / (N : ℝ)) atTop (𝓝 1)

/-- Integer core: for every `M`, eventually `M N ≤ M c(N) + N`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    M * N ≤ M * count (fun n ↦ Erdos456.m n < Erdos456.p n) N + N

theorem main : H1 → H2 → type_of% @Erdos456.erdos_456.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos456_erdos_456_parts_i_R2
