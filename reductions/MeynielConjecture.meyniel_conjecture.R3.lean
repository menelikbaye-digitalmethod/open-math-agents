import FormalConjectures.Wikipedia.MeynielConjecture

/-!
# Meyniel's conjecture: an integer core `c(G)^2 ≤ C |V|`

The target is the real bound `c(G) ≤ C √|V|`. `H2` is the integer core: a natural `C` with
`c(G)^2 ≤ C |V|` for every finite connected graph. `H1` is the bridge: taking square roots,
`c(G) ≤ √C √|V| ≤ (√C + 1) √|V|`, and `√C + 1 > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R3

open Filter

/-- Bridge: the integer square bound gives the real square-root bound. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      MeynielConjecture.copNumber G ^ 2 ≤ C * Fintype.card V) →
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      (MeynielConjecture.copNumber G : ℝ) ≤ C * Real.sqrt (Fintype.card V)

/-- Integer core: `c(G)^2 ≤ C |V|` for every finite connected graph. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    MeynielConjecture.copNumber G ^ 2 ≤ C * Fintype.card V

theorem main : H1 → H2 → type_of% @MeynielConjecture.meyniel_conjecture := fun h1 h2 => h1 h2

end OMA.R_MeynielConjecture_meyniel_conjecture_R3
