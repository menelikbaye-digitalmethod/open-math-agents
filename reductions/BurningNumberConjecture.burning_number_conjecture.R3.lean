import FormalConjectures.Paper.BurningNumberConjecture

/-!
# Burning number conjecture: an integer core with `Nat.sqrt`

The target is `b(G) ≤ ⌈√|V|⌉`, a real square root under a ceiling. `H2` is the integer core:
`b(G) ≤ Nat.sqrt (|V| - 1) + 1` for every finite connected graph. `H1` is the bridge: a connected
graph has `|V| ≥ 1`, and `s = Nat.sqrt (|V| - 1)` satisfies `s² ≤ |V| - 1 < |V|`, so `s < √|V|`,
i.e. `s + 1 ≤ ⌈√|V|⌉`.
-/

-- Credit: @dogaozden

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R3

/-- Bridge: the integer `Nat.sqrt` bound gives the real ceiling bound. -/
def H1 : Prop :=
  (∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      BurningNumberConjecture.burningNumber G ≤ Nat.sqrt (Fintype.card V - 1) + 1) →
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      BurningNumberConjecture.burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊

/-- Integer core: `b(G) ≤ Nat.sqrt (|V| - 1) + 1` for every finite connected graph. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    BurningNumberConjecture.burningNumber G ≤ Nat.sqrt (Fintype.card V - 1) + 1

theorem main : H1 → H2 → type_of% @BurningNumberConjecture.burning_number_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R3
