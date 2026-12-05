import FormalConjectures.ErdosProblems.«75»

/-!
# Erdős Problem 75: an integer core with exponents `1 - 1/m`

The target asks for a graph of chromatic number and size `ℵ₁` in which, for every `ε > 0`, eventually every
`n`-vertex subgraph has an independent set of size `> n^(1-ε)`. `H2` is the integer core with the same graph:
for every `m ≥ 1`, eventually every `n`-vertex subgraph has an independent set `I` with `n^(m-1) < |I|^m`
(natural powers). `H1` is the bridge: given `ε`, pick `m` with `1/m < ε`; then
`n^(1-ε) ≤ n^(1-1/m) = (n^(m-1))^(1/m) < (|I|^m)^(1/m) = |I|`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos75_erdos_75_R2

open Filter Asymptotics Cardinal

/-- Bridge: the integer bounds `n^(m-1) < |I|^m` for every `m ≥ 1` give `|I| > n^(1-ε)` for every `ε > 0`. -/
def H1 : Prop :=
  (∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      #V = ℵ_ 1 ∧
      ∀ m : ℕ, 0 < m →
        ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
            H.verts.ncard = n →
            ∃ (I : Finset V),
              (I : Set V) ⊆ H.verts ∧
              G.IsIndepSet (I : Set V) ∧
              n ^ (m - 1) < I.card ^ m) →
    ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      #V = ℵ_ 1 ∧
      ∀ ε > (0 : ℝ),
        ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
            H.verts.ncard = n →
            ∃ (I : Finset V),
              (I : Set V) ⊆ H.verts ∧
              G.IsIndepSet (I : Set V) ∧
              (I.card : ℝ) > (n : ℝ) ^ (1 - ε)

/-- Integer core: the same kind of graph, with eventually `n^(m-1) < |I|^m` for every `m ≥ 1`. -/
def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      #V = ℵ_ 1 ∧
      ∀ m : ℕ, 0 < m →
        ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
            H.verts.ncard = n →
            ∃ (I : Finset V),
              (I : Set V) ⊆ H.verts ∧
              G.IsIndepSet (I : Set V) ∧
              n ^ (m - 1) < I.card ^ m

theorem main : H1 → H2 → type_of% @Erdos75.erdos_75 := fun h1 h2 => h1 h2

end OMA.R_Erdos75_erdos_75_R2
