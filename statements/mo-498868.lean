import Mathlib

/-!
# MathOverflow 498868: in a nonempty Baire space, the first player has no winning strategy in the Choquet game

Source: https://mathoverflow.net/questions/498868
Credit: @YevhenDiachenko0

The Choquet game on a topological space `X`: the first player chooses a nonempty open set `U_0`,
the second player a nonempty open set `V_0 ⊆ U_0`, the first player a nonempty open set
`U_1 ⊆ V_0`, and so on. The first player wins if `⋂ n, U_n = ⋂ n, V_n` is empty.
The question asks for a proof of the direction of Oxtoby's theorem saying that if `X` is a nonempty
Baire space, then the first player does not have a winning strategy. `main` is that statement.

Conventions: a strategy of the first player is a function `σ` of the list of the moves made so far
by the second player, listed with the most recent move first (`σ []` is the opening move `U_0`, and
`σ [V_n, ..., V_0]` is `U_(n+1)`). `Legal σ p` says that every move in the history `p` is a
nonempty open subset of the answer of `σ` to the earlier moves. `IsStrategy σ` says that after every
legal history `σ` answers with a nonempty open set contained in the last move of the second player.
`Wins σ` says that every infinite run `V 0, V 1, ...` of the second player that is legal against
`σ` has `⋂ n, V n = ∅` (this intersection equals `⋂ n, U_n` because `U_(n+1) ⊆ V_n ⊆ U_n`).
-/

namespace OMA.S_mo_498868

/-- `Legal σ p`: the list `p` of moves of the second player (most recent move first) is a legal
history against the strategy `σ` of the first player: every move `V` is a nonempty open subset of
the first player's preceding move `σ q`, where `q` is the history before `V`. -/
def Legal {X : Type*} [TopologicalSpace X] (σ : List (Set X) → Set X) : List (Set X) → Prop
  | [] => True
  | V :: q => Legal σ q ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ σ q

/-- `σ` is a strategy for the first player: after every legal history it answers with a nonempty
open set, contained in the last move of the second player (if there is one). -/
def IsStrategy {X : Type*} [TopologicalSpace X] (σ : List (Set X) → Set X) : Prop :=
  ∀ p : List (Set X), Legal σ p →
    IsOpen (σ p) ∧ (σ p).Nonempty ∧ ∀ V q, p = V :: q → σ p ⊆ V

/-- The history after `n` moves of the second player playing `V 0, V 1, ...`. -/
def hist {X : Type*} (V : ℕ → Set X) : ℕ → List (Set X)
  | 0 => []
  | n + 1 => V n :: hist V n

/-- `σ` is winning for the first player: every run played according to `σ` has empty
intersection. -/
def Wins {X : Type*} [TopologicalSpace X] (σ : List (Set X) → Set X) : Prop :=
  ∀ V : ℕ → Set X, (∀ n, Legal σ (hist V n)) → ⋂ n, V n = ∅

theorem main : ∀ (X : Type*) [TopologicalSpace X] [Nonempty X] [BaireSpace X],
    ¬ ∃ σ : List (Set X) → Set X, IsStrategy σ ∧ Wins σ := by
  sorry

end OMA.S_mo_498868
