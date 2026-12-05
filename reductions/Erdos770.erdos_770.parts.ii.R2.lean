import FormalConjectures.ErdosProblems.«770»

/-!
# Erdős Problem 770 (ii): an integer core for `liminf h(n) = ∞`

`h(n) ∈ ℕ∞` is the least `m > 2` with `gcd(2ⁿ - 1, …, mⁿ - 1) = 1`. `H2` is the integer core: for
every natural `M`, for all large `n`, no natural `m` with `2 < m ≤ M` has
`gcd(2ⁿ - 1, …, mⁿ - 1) = 1`. `H1` is the bridge: then every member of the defining set exceeds `M`
(the value `⊤` trivially), so `M < h(n)` eventually; hence `liminf h ≥ M` for all `M`, i.e. `= ⊤`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos770_erdos_770_parts_ii_R2

open Set ENat Filter

/-- Bridge: the eventual non-coprimality for all `m ≤ M` gives `liminf h = ⊤`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 2 < m → m ≤ M →
      ((Finset.Icc 2 m).image fun i => (i ^ n - 1)).gcd id ≠ 1) →
    liminf Erdos770.h atTop = ⊤

/-- Integer core: eventually `gcd(2ⁿ - 1, …, mⁿ - 1) ≠ 1` for every `2 < m ≤ M`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 2 < m → m ≤ M →
    ((Finset.Icc 2 m).image fun i => (i ^ n - 1)).gcd id ≠ 1

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos770_erdos_770_parts_ii_R2
