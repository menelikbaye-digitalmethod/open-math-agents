import OMAStatements.S_opg_nearly_spanning_regular_subgraphs

/-!
# Nearly spanning regular subgraphs: an integer core over densities `1 - 1/j`

The target quantifies over real `ε > 0` with the real bound `(1 - ε)|V| ≤ |S|`. `H2` is the integer
core: for every `j ≥ 1` (and every `k ≥ 1`) the same statement with `(j - 1)|V| ≤ j |S|`.
`H1` is the bridge: given `ε > 0` pick `j` with `1/j < ε`; then `|S| ≥ (1 - 1/j)|V| ≥ (1 - ε)|V|`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_nearly_spanning_regular_subgraphs_R1

open OMA.S_opg_nearly_spanning_regular_subgraphs

/-- Bridge: the integer density statements for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∀ k : ℕ, 0 < k → ∃ r₀ : ℕ,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
        r₀ ≤ r → G.IsRegularOfDegree r →
        ∃ (S : Finset V) (H : SimpleGraph V), H ≤ G ∧
          (∀ v w, H.Adj v w → v ∈ S) ∧
          (∀ v ∈ S, Nat.card {w : V // H.Adj v w} = k) ∧
          (j - 1) * Fintype.card V ≤ j * S.card) →
    ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 0 < k → ∃ r₀ : ℕ,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
        r₀ ≤ r → G.IsRegularOfDegree r →
        ∃ (S : Finset V) (H : SimpleGraph V), H ≤ G ∧
          (∀ v w, H.Adj v w → v ∈ S) ∧
          (∀ v ∈ S, Nat.card {w : V // H.Adj v w} = k) ∧
          (1 - ε) * (Fintype.card V : ℝ) ≤ (S.card : ℝ)

/-- Integer core: the statement with `(j - 1)|V| ≤ j |S|` for every `j ≥ 1`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ k : ℕ, 0 < k → ∃ r₀ : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
      r₀ ≤ r → G.IsRegularOfDegree r →
      ∃ (S : Finset V) (H : SimpleGraph V), H ≤ G ∧
        (∀ v w, H.Adj v w → v ∈ S) ∧
        (∀ v ∈ S, Nat.card {w : V // H.Adj v w} = k) ∧
        (j - 1) * Fintype.card V ≤ j * S.card

theorem main : H1 → H2 → type_of% @OMA.S_opg_nearly_spanning_regular_subgraphs.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_nearly_spanning_regular_subgraphs_R1
