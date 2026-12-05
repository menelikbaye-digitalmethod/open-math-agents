import Mathlib

/-!
# What is the asymptotic dynamics of the winning position in this game?

Source: https://mathoverflow.net/questions/363032
Credit: @Nekonomist

Question (MathOverflow 363032, 2020; CC BY-SA 4.0). `n` players indexed `1, 2, …, n` play a mock
duel. Starting from player `1`, the players take turns in the order `1, 2, …, n, 1, 2, …`. In
his turn, a player randomly chooses one of the other remaining players as target and fires one
shot at him; if hit, the target is removed from the game. Whoever survives to the last is the
winner. All players hit their target with the same probability `0 < p ≤ 1`. Let `B(n)` be the
player with the highest winning probability in the `n`-player game. In particular:
* Does `lim_{n → ∞} B(n) / n` exist for any `p`?
* Is `lim_{n → ∞} B(n) = 1` if `p` is sufficiently small?

`main` states that the answer to both questions is yes.

Translation choices:
* the game is the absorbing Markov chain on states `(A, i)`: `A` is the set of remaining players
  and `i ∈ A` the player about to shoot. If `|A| ≥ 2`, the shooter picks each other remaining
  player with probability `1 / (|A| - 1)` and hits with probability `p`. Then the turn passes to
  the next remaining player after `i` in the cyclic order `1, …, n` (`nextShooter`). States with
  `|A| ≤ 1`, and the unused states with `i ∉ A`, are absorbing;
* players are `Fin n` internally (player `k` of the source is `k - 1`), and the game starts at
  `(all players, player 1)`;
* the winning probability `s p n k` of player `k` is the probability that the chain is ever
  absorbed with `k` the only remaining player. Absorbed states stay put, so this is the supremum
  over `t` of the probability of being in such a state at time `t`;
* `B(n)` need not be unique, so both questions are stated for every choice `B` of a player with
  the highest winning probability for each `n ≥ 1` (`IsBest`);
* "for any `p`" in the first question is read as "for every `p ∈ (0, 1]`", and the limit is a
  real limit; "sufficiently small" is "for all `p ∈ (0, p₀]` for some `p₀ > 0`".
-/

namespace OMA.S_mo_363032

open Filter Topology

/-- A state of the game with `n` players: the set of remaining players and the player about to
shoot. -/
abbrev State (n : ℕ) := Finset (Fin n) × Fin n

/-- The next player after `i` in the cyclic order `1, …, n` among the remaining players `A`. -/
def nextShooter {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (A.filter fun j ↦ i < j).Nonempty then (A.filter fun j ↦ i < j).min' h
  else if h' : A.Nonempty then A.min' h' else i

/-- One turn of the game, as a transition matrix on the states. -/
noncomputable def step (p : ℝ) (n : ℕ) : Matrix (State n) (State n) ℝ := fun x y ↦
  if x.1.card ≤ 1 ∨ x.2 ∉ x.1 then (if y = x then 1 else 0)
  else
    (1 - p) * (if y = (x.1, nextShooter x.1 x.2) then 1 else 0) +
      ∑ t ∈ x.1.erase x.2,
        p / ((x.1.card : ℝ) - 1) *
          (if y = (x.1.erase t, nextShooter (x.1.erase t) x.2) then 1 else 0)

/-- The probability that player `k` (in `Fin n`) wins the `n`-player game: the supremum over `t`
of the probability that, after `t` turns from `(all players, first player)`, `k` is the only
remaining player. -/
noncomputable def winProb (p : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  ⨆ t : ℕ, ∑ j : Fin n, (step p n ^ t) (Finset.univ, ⟨0, Fin.pos k⟩) ({k}, j)

/-- `s(n, k)`: the winning probability of player `k ∈ {1, …, n}` in the `n`-player game. -/
noncomputable def s (p : ℝ) (n k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then winProb p n ⟨k - 1, by omega⟩ else 0

/-- Player `b ∈ {1, …, n}` has the highest winning probability in the `n`-player game. -/
def IsBest (p : ℝ) (n b : ℕ) : Prop :=
  1 ≤ b ∧ b ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → s p n k ≤ s p n b

/-- (1) For every `p ∈ (0, 1]`, `B(n) / n` converges; (2) for all sufficiently small `p > 0`,
`B(n) → 1`. Both are stated for every choice `B(n)` of a best player. -/
theorem main :
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∀ B : ℕ → ℕ, (∀ n, 1 ≤ n → IsBest p n (B n)) →
        ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (B n : ℝ) / n) atTop (𝓝 L)) ∧
      ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ B : ℕ → ℕ,
        (∀ n, 1 ≤ n → IsBest p n (B n)) → Tendsto (fun n : ℕ ↦ (B n : ℝ)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_363032
