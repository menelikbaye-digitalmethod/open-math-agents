import OMAStatements.S_opg_coloring_random_subgraphs

/-!
# Coloring random subgraphs: a cleared-denominator core with `c = 1/(m+1)`

The target asks for `c > 0` with `c χ/log χ < E[χ(G_{1/2})]` for every graph with `χ ≥ 2`. `H2` is the
cleared-denominator core: a natural `m` with `χ < (m+1)·log χ·E[χ(G_{1/2})]`. `H1` is the bridge: the core forces
`log χ > 0` (it fails when `log χ = 0`), and then dividing gives the target with `c = 1/(m+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_coloring_random_subgraphs_R1

open Filter Asymptotics

/-- Bridge: `χ < (m+1) log χ E` gives `χ/((m+1) log χ) < E`. -/
def H1 : Prop :=
  (∃ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
      (G.chromaticNumber.toNat : ℝ) <
        ((m : ℝ) + 1) * (Real.log (G.chromaticNumber.toNat : ℝ) * OMA.S_opg_coloring_random_subgraphs.expectedChromaticHalf G)) →
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
      c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) <
        OMA.S_opg_coloring_random_subgraphs.expectedChromaticHalf G

/-- Cleared-denominator core: some natural `m` with `χ < (m+1)·log χ·E[χ(G_{1/2})]` whenever `χ ≥ 2`. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
      (G.chromaticNumber.toNat : ℝ) <
        ((m : ℝ) + 1) * (Real.log (G.chromaticNumber.toNat : ℝ) * OMA.S_opg_coloring_random_subgraphs.expectedChromaticHalf G)

theorem main : H1 → H2 → type_of% @OMA.S_opg_coloring_random_subgraphs.main := fun h1 h2 => h1 h2

end OMA.R_opg_coloring_random_subgraphs_R1
