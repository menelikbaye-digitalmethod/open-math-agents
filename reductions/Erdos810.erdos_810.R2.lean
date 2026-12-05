import FormalConjectures.ErdosProblems.«810»

/-!
# Erdős 810: an integer core with `ε = 1/(m+1)`

The target asks for `ε > 0` such that eventually some graph on `n` vertices with at least `ε n²` edges has a
C4-rainbow colouring. `H2` is the integer core: a natural `m` such that eventually there is such a graph with
`n² ≤ (m+1)·|E(G)|`. `H1` is the bridge: take `ε = 1/(m+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos810_erdos_810_R2

open Filter Asymptotics

/-- Bridge: the natural `m` with `n² ≤ (m+1)|E(G)|` gives `ε = 1/(m+1)`. -/
def H1 : Prop :=
  (∃ m : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), ∃ color : Fin n → Fin n → Fin n,
        n ^ 2 ≤ (m + 1) * G.edgeSet.ncard ∧ Erdos810.C4RainbowColoring G color) →
    ∃ ε > 0, ∀ᶠ n in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), ∃ color : Fin n → Fin n → Fin n,
        ε * (n : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧ Erdos810.C4RainbowColoring G color

/-- Integer core: a natural `m` such that eventually a C4-rainbow-colourable graph has `n² ≤ (m+1)|E(G)|`. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), ∃ color : Fin n → Fin n → Fin n,
        n ^ 2 ≤ (m + 1) * G.edgeSet.ncard ∧ Erdos810.C4RainbowColoring G color

theorem main : H1 → H2 → type_of% @Erdos810.erdos_810 := fun h1 h2 => h1 h2

end OMA.R_Erdos810_erdos_810_R2
