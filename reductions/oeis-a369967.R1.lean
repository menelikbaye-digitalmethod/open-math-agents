import OMAStatements.S_oeis_a369967

/-!
# A369967 (arithmetic derivative mod 5): an integer core for the limit `1/5`

The target asks that `S(N)/N → 1/5`. `H2` is the integer core: for every natural `k` there is `N`
with `(k+1)·|5·S(N) - 1·N| < 5·N` for all `N ≥ N`. `H1` is the bridge:
`|S(N)/N - 1/5| = |5·S(N) - 1·N| / (5·N) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a369967_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `S(N)/N → 1/5`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |5 * (((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 5 * (((N) : ℕ) : ℤ)) →
    Filter.Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 / 5))

/-- Integer core: for each `k`, eventually `(k+1)|5·S(N) - 1·N| < 5·N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |5 * (((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 5 * (((N) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369967.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a369967_R1
