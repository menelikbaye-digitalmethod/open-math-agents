import Mathlib

open Cardinal

namespace OMA.S_mo_429788

/-- The well-ordered type `κ.ord.ToType`, of order type the initial ordinal of `κ`.
Its elements stand for the ordinals `α < κ`: they index the turns of a game of length `κ`,
and they are also the moves (each move is an ordinal `β < κ`). -/
abbrev Idx (κ : Cardinal.{0}) : Type := κ.ord.ToType

/-- An element of `κ^{<κ}`: a sequence of ordinals `< κ` whose length is an ordinal `α < κ`.
The pair `⟨a, f⟩` is the sequence of length `a` (i.e. of length the ordinal that `a` stands
for) whose `i`-th entry is `f i` for every `i < a`. -/
abbrev Position (κ : Cardinal.{0}) : Type := Σ a : Idx κ, (Set.Iio a → Idx κ)

/-- The initial segment of length `b ≤ a` of the position `p = ⟨a, f⟩`. -/
def Position.restrict {κ : Cardinal.{0}} (p : Position κ) (b : Idx κ) (h : b ≤ p.1) :
    Position κ :=
  ⟨b, fun i => p.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩⟩

/-- A tree `T ⊆ κ^{<κ}`: a set of positions closed under taking initial segments. -/
def IsTree {κ : Cardinal.{0}} (T : Set (Position κ)) : Prop :=
  ∀ p ∈ T, ∀ (b : Idx κ) (h : b ≤ p.1), p.restrict b h ∈ T

/-- The initial segment of length `a` of a sequence `x` of length `κ`. -/
def initSeg {κ : Cardinal.{0}} (x : Idx κ → Idx κ) (a : Idx κ) : Position κ :=
  ⟨a, fun i => x i.1⟩

/-- A strategy (for either player): it assigns a move to every position. A player only uses
its strategy at the positions where it is that player's turn to move. -/
abbrev Strategy (κ : Cardinal.{0}) : Type := Position κ → Idx κ

/-- The play of length `κ` produced when player 1 uses `s₁` and player 2 uses `s₂`.
The turn order is given by `turn`: at turn `α < κ` player 1 moves if `turn α = true` and
player 2 moves if `turn α = false` (the question uses the parity of `α`; any turn order is
allowed here). The move at turn `a` is the chosen strategy applied to the play so far. -/
noncomputable def play {κ : Cardinal.{0}} (turn : Ordinal.{0} → Bool) (s₁ s₂ : Strategy κ) :
    Idx κ → Idx κ :=
  WellFounded.fix (wellFounded_lt (α := Idx κ)) fun a rec =>
    if turn (Ordinal.ToType.toOrd a).1 then s₁ ⟨a, fun i => rec i.1 i.2⟩
    else s₂ ⟨a, fun i => rec i.1 i.2⟩

/-- In the `κ`-open game `G_T`, player 1 wins the play `x` iff `x` eventually leaves `T`,
i.e. some initial segment of `x` (of length `< κ`) is not in `T`. -/
def PlayerOneWins {κ : Cardinal.{0}} (T : Set (Position κ)) (x : Idx κ → Idx κ) : Prop :=
  ∃ a : Idx κ, initSeg x a ∉ T

/-- `κ` is LOI (limited open indeterminacies) for the turn order `turn`: for every tree
`T ⊆ κ^{<κ}`, one of the two players has a set `S` of fewer than `2^κ` strategies such that
every strategy of the other player is beaten by some element of `S`. -/
def IsLOI (turn : Ordinal.{0} → Bool) (κ : Cardinal.{0}) : Prop :=
  ∀ T : Set (Position κ), IsTree T →
    (∃ S : Set (Strategy κ), #S < 2 ^ κ ∧
        ∀ s₂ : Strategy κ, ∃ s₁ ∈ S, PlayerOneWins T (play turn s₁ s₂)) ∨
    (∃ S : Set (Strategy κ), #S < 2 ^ κ ∧
        ∀ s₁ : Strategy κ, ∃ s₂ ∈ S, ¬ PlayerOneWins T (play turn s₁ s₂))

/-- Answer to the question (yes, and more): ZFC proves that there is an uncountable LOI
cardinal, for every turn order (in particular for the parity order of the question), so the
existence of an uncountable LOI cardinal is consistent. -/
theorem main : ∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ ∀ turn : Ordinal.{0} → Bool, IsLOI turn κ := by
  sorry

end OMA.S_mo_429788
