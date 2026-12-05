import OMAStatements.S_erdos_371

/-!
# Erdős 371: an integer core for density `1/2`

The target asks that the proportion of `n ≤ N` with `P(n) < P(n+1)` tends to `1/2`. `H2` is the integer core:
for every natural `k` there is `N₀` with `(k+1)·|2·count(N) - N| < 2N` for all `N ≥ N₀`. `H1` is the bridge:
`|count(N)/N - 1/2| = |2·count(N) - N|/(2N) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_371_R3

open Filter Asymptotics

/-- Bridge: the integer bounds `(k+1)|2·count(N) - N| < 2N` give `count(N)/N → 1/2`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card : ℕ) : ℤ) - 1 * N| < 2 * N) →
    Filter.Tendsto (fun N : ℕ =>
        ((((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card : ℕ) : ℝ) / N)
      Filter.atTop (nhds (1 / 2))

/-- Integer core: for each `k`, eventually `(k+1)|2·count(N) - N| < 2N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card : ℕ) : ℤ) - 1 * N| < 2 * N

theorem main : H1 → H2 → type_of% @OMA.S_erdos_371.main := fun h1 h2 => h1 h2

end OMA.R_erdos_371_R3
