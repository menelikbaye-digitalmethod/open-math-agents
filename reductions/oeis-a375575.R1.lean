import OMAStatements.S_oeis_a375575

/-!
# A375575 (digit frequencies): an integer core for the limit `1/10`

The target asks that `#{a = d}/#{a ≠ -1} → 1/10`. `H2` is the integer core (same hypotheses): for every natural `k` there is `N₀`
with `(k+1)·|10·#{a = d} - 1·#{a ≠ -1}| < 10·#{a ≠ -1}` for all `N ≥ N₀`. `H1` is the bridge:
`|#{a = d}/#{a ≠ -1} - 1/10| = |10·#{a = d} - 1·#{a ≠ -1}| / (10·#{a ≠ -1}) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a375575_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `#{a = d}/#{a ≠ -1} → 1/10`. -/
def H1 : Prop :=
  (∀ d : ℕ, d < 10 →
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card) : ℕ) : ℤ) - 1 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)| < 10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)) →
    ∀ d : ℕ, d < 10 →
    Filter.Tendsto (fun N : ℕ => ((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card : ℝ) / ((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card : ℝ)))) Filter.atTop (nhds (1 / 10 : ℝ))

/-- Integer core: for each `k`, eventually `(k+1)|10·#{a = d} - 1·#{a ≠ -1}| < 10·#{a ≠ -1}`. -/
def H2 : Prop :=
  ∀ d : ℕ, d < 10 →
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card) : ℕ) : ℤ) - 1 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)| < 10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375575.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a375575_R1
