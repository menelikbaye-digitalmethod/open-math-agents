import OMAStatements.S_erdos_301

/-!
# Erdős Problem 301: an integer core for `f(N)/N → 1/2`

The target is a real limit. `H2` is the integer core: for every `m ≥ 1` there is `N₀` with
`m N ≤ 2 m f(N) + N` and `2 m f(N) ≤ m N + N` for all `N ≥ N₀` (with `N ≥ 1`), i.e.
`|f(N)/N - 1/2| ≤ 1/(2m)`. `H1` is the bridge: dividing by `2 m N` gives that bound, and taking
`m > 1/ε` gives convergence to `1/2`.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_301_R2

open Filter
open scoped Topology

/-- Bridge: two-sided integer bounds with tolerance `1/(2m)` for every `m` give `f(N)/N → 1/2`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N ∧
      m * N ≤ 2 * m * OMA.S_erdos_301.f N + N ∧ 2 * m * OMA.S_erdos_301.f N ≤ m * N + N) →
    Tendsto (fun N : ℕ => (OMA.S_erdos_301.f N : ℝ) / N) atTop (𝓝 (1 / 2))

/-- Integer core: `|2 m f(N) - m N| ≤ N` eventually, for every `m ≥ 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N ∧
    m * N ≤ 2 * m * OMA.S_erdos_301.f N + N ∧ 2 * m * OMA.S_erdos_301.f N ≤ m * N + N

theorem main : H1 → H2 → type_of% @OMA.S_erdos_301.main := fun h1 h2 => h1 h2

end OMA.R_erdos_301_R2
