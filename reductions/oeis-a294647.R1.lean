import OMAStatements.S_oeis_a294647

/-!
# A294647 (difference Kolakoski): an integer core for the limit `1/2`

The target asks that `#{i ≤ n : a(i) = 1}/n → 1/2`. `H2` is the integer core (same hypotheses): for every natural `k` there is `N₀`
with `(k+1)·|2·#{i ≤ n : a(i) = 1} - 1·n| < 2·n` for all `n ≥ N₀`. `H1` is the bridge:
`|#{i ≤ n : a(i) = 1}/n - 1/2| = |2·#{i ≤ n : a(i) = 1} - 1·n| / (2·n) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a294647_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `#{i ≤ n : a(i) = 1}/n → 1/2`. -/
def H1 : Prop :=
  (∀ a : ℕ → ℕ, OMA.S_oeis_a294647.IsDiffKolakoski a →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * (((((Finset.Icc 1 n).filter (fun i => a i = 1)).card) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 2 * (((n) : ℕ) : ℤ)) →
    ∀ a : ℕ → ℕ, OMA.S_oeis_a294647.IsDiffKolakoski a →
    Filter.Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter (fun i => a i = 1)).card : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2))

/-- Integer core: for each `k`, eventually `(k+1)|2·#{i ≤ n : a(i) = 1} - 1·n| < 2·n`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a294647.IsDiffKolakoski a →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * (((((Finset.Icc 1 n).filter (fun i => a i = 1)).card) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 2 * (((n) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294647.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a294647_R1
