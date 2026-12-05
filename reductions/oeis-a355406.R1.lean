import OMAStatements.S_oeis_a355406

/-!
# A355406 (Collatz maximal power 16): an integer core for the limit `1/16`

The target asks that `C(N)/N → 1/16`. `H2` is the integer core: for every natural `k` there is `N₀`
with `(k+1)·|16·C(N) - 1·N| < 16·N` for all `N ≥ N₀`. `H1` is the bridge:
`|C(N)/N - 1/16| = |16·C(N) - 1·N| / (16·N) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a355406_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `C(N)/N → 1/16`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |16 * (((Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧ OMA.S_oeis_a355406.maxPow2 k ≠ 16})) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 16 * (((N) : ℕ) : ℤ)) →
    Filter.Tendsto (fun N : ℕ => ((Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧ OMA.S_oeis_a355406.maxPow2 k ≠ 16}) : ℝ)) / (N : ℝ)) Filter.atTop (nhds (1 / 16 : ℝ))

/-- Integer core: for each `k`, eventually `(k+1)|16·C(N) - 1·N| < 16·N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |16 * (((Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧ OMA.S_oeis_a355406.maxPow2 k ≠ 16})) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 16 * (((N) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355406.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a355406_R1
