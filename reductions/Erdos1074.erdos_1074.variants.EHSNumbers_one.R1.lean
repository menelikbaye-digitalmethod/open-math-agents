import FormalConjectures.ErdosProblems.«1074»

/-!
# Erdős Problem 1074 (density one): an integer core

With `c(n) = #{m < n : m is EHS}`, the target is `c(n)/n → 1`. `H2` is the integer core: for every
natural `M`, for all large `n`, `M n ≤ M c(n) + n` (i.e. `M (n - c(n)) ≤ n`). `H1` is the bridge:
`c(n) ≤ n`, so `|c(n)/n - 1| ≤ 1/M` eventually, and the partial density relative to `ℕ` is exactly
`c(n)/n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1

open Filter
open scoped Topology

/-- Bridge: `M (n - c(n)) ≤ n` eventually for every `M` gives density one. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      M * n ≤ M * (Erdos1074.EHSNumbers ∩ Set.Iio n).ncard + n) →
    Erdos1074.EHSNumbers.HasDensity 1

/-- Integer core: for every `M`, eventually `M n ≤ M c(n) + n`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    M * n ≤ M * (Erdos1074.EHSNumbers ∩ Set.Iio n).ncard + n

theorem main : H1 → H2 → type_of% @Erdos1074.erdos_1074.variants.EHSNumbers_one :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1
