import FormalConjectures.ErdosProblems.«393»

/-!
# Erdős Problem 393: a combinatorial core for `f(n) → ∞`

`f(n)` is the least `m ≥ 1` such that `n!` is a product of distinct integers in `[a, a + m]` using
both endpoints. `H2` is the core with no infimum: for every `M`, for all large `n`, no such
factorisation of `n!` has width `m ∈ [1, M]`. `H1` is the bridge: for `n ≥ 2` the factorisation
`n! = 1 · 2 ⋯ n` (width `n - 1`) shows the defining set is nonempty, so `f(n)` is attained, and
by `H2` it exceeds `M`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos393_erdos_393_R2

open Filter
open scoped Nat

/-- Bridge: no factorisation of `n!` of width at most `M` (eventually, for each `M`) gives `f(n) → ∞`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ a : ℕ, ∀ s ⊆ Finset.Icc a (a + m),
      a ∈ s → a + m ∈ s → ∏ i ∈ s, i ≠ n !) →
    Tendsto Erdos393.f atTop atTop

/-- Core: for every `M`, for all large `n`, `n!` has no factorisation of width `m ∈ [1, M]`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ a : ℕ, ∀ s ⊆ Finset.Icc a (a + m),
    a ∈ s → a + m ∈ s → ∏ i ∈ s, i ≠ n !

theorem main : H1 → H2 → type_of% @Erdos393.erdos_393 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos393_erdos_393_R2
