import FormalConjectures.ErdosProblems.«87»

/-!
# Erdős Problem 87 (i): an integer core for `R(G) > (1 - ε)^k R(k)`

The target quantifies over real `ε ∈ (0, 1)` with real powers `(1 - ε)^k`. `H2` is the integer
core over `1 - ε = (j+1)/(j+2)`: for every `j`, eventually in `k`, every graph `G` of chromatic
number `k` has `(j+1)^k R(k) < (j+2)^k R(G)` in `ℕ`. `H1` is the bridge: for `ε ∈ (0,1)` pick
`j` with `1/(j+2) ≤ ε`, so `0 ≤ 1 - ε ≤ (j+1)/(j+2)`; then
`(1-ε)^k R(k) ≤ ((j+1)/(j+2))^k R(k) < R(G)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos87_erdos_87_parts_i_R2

open Filter

/-- Bridge: the integer bounds for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
        (j + 1) ^ k * SimpleGraph.diagonalRamsey k < (j + 2) ^ k * SimpleGraph.diagonalGraphRamsey G) →
    ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
        (SimpleGraph.diagonalGraphRamsey G : ℝ) >
          (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)

/-- Integer core: `(j+2)^k R(G) > (j+1)^k R(k)` eventually, for every `j`. -/
def H2 : Prop :=
  ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      (j + 1) ^ k * SimpleGraph.diagonalRamsey k < (j + 2) ^ k * SimpleGraph.diagonalGraphRamsey G

theorem main : H1 → H2 → type_of% @Erdos87.erdos_87.parts.i := fun h1 h2 => h1 h2

end OMA.R_Erdos87_erdos_87_parts_i_R2
