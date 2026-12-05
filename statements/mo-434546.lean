import Mathlib

/-!
# Another determinacy-related cardinal characteristic

Source: https://mathoverflow.net/questions/434546
Credit: @bry789123-star

The post states (and proves in an edit) the following easy result: if `G` is a game in which
neither player has a winning strategy, then for any countable set `S` of strategies for one
player there is a single strategy for the other player beating every strategy in `S`. Here a
game is the usual two-player perfect-information game of length `ω` on `ω` with payoff set
`A ⊆ ω^ω`: player I plays at even times, player II at odd times, and player I wins the play `x`
iff `x ∈ A`. A strategy is a map from finite positions to moves (only used at that player's
turns); `τ` beats `σ` means the play of `σ` against `τ` is a win for the owner of `τ` (stated
as: every play following both is such a win; there is exactly one such play). Both cases
(`S` a set of strategies of player I, or of player II) are stated. The post's actual question
(consistency of the victory number exceeding `ω₁`) is not stated here.
-/

namespace OMA.S_mo_434546

/-- The position (finite sequence of moves) after `n` moves of the play `x`. -/
def pos (x : ℕ → ℕ) (n : ℕ) : List ℕ := List.ofFn fun i : Fin n => x i

/-- The play `x` follows the strategy `σ` of player I (who moves at even times). -/
def FollowsI (σ : List ℕ → ℕ) (x : ℕ → ℕ) : Prop := ∀ n, Even n → x n = σ (pos x n)

/-- The play `x` follows the strategy `τ` of player II (who moves at odd times). -/
def FollowsII (τ : List ℕ → ℕ) (x : ℕ → ℕ) : Prop := ∀ n, Odd n → x n = τ (pos x n)

theorem main : ∀ A : Set (ℕ → ℕ),
    (¬ ∃ σ : List ℕ → ℕ, ∀ x, FollowsI σ x → x ∈ A) →
    (¬ ∃ τ : List ℕ → ℕ, ∀ x, FollowsII τ x → x ∉ A) →
    (∀ S : Set (List ℕ → ℕ), S.Countable →
        ∃ τ : List ℕ → ℕ, ∀ σ ∈ S, ∀ x, FollowsI σ x → FollowsII τ x → x ∉ A) ∧
    (∀ S : Set (List ℕ → ℕ), S.Countable →
        ∃ σ : List ℕ → ℕ, ∀ τ ∈ S, ∀ x, FollowsI σ x → FollowsII τ x → x ∈ A) := by
  sorry

end OMA.S_mo_434546
