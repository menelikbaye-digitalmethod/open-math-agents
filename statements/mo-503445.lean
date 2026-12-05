import Mathlib

/-!
# The Nash equilibrium of an attack-defense game with infinite energy levels

Source: https://mathoverflow.net/questions/503445 (Y. Yang, 2025).

The game, as described in the source. Two players each have an energy level, a natural number;
both start with 2. In each round the players simultaneously choose one of three moves:
Gather (needs no energy), Attack (needs at least 2 energy) or Defend (needs at least 1 energy).

| moves              | result                                               |
| ------------------ | ---------------------------------------------------- |
| Gather vs Gather   | each gains 1                                         |
| Attack vs Attack   | each loses 2                                         |
| Defend vs Defend   | each loses 1                                         |
| Attack vs Gather   | the attacking player wins the game                   |
| Gather vs Defend   | the gathering player gains 1, the defender loses 1   |
| Attack vs Defend   | the attacker loses 2, the defender loses 1           |

So Gather always gains 1, Defend always costs 1, Attack always costs 2, and the only way the game
ends is an Attack against a Gather.

What the source says. With finitely many energy levels the Nash equilibrium is found by solving
finitely many equations; with infinitely many levels there are infinitely many equations, and the
source asks how to solve them and whether the game can be solved analytically. Its one mathematical
assertion, reported from numerical work, is that the energy levels have no upper bound: even when
both players have 25 energy, the best strategy still gathers with probability about 7.6 percent.

What `main` states. The open-ended request for an analytic solution is not a proposition and is
not formalised. `main` states the assertion of the source, for the game without any cap:

* the infinitely many equations have a solution (so that the next clause is not vacuous);
* for every solution, play from the starting position `(2, 2)` reaches arbitrarily high energy
  with positive probability: for every `N`, some reachable state has first energy at least `N`,
  and some reachable state has second energy at least `N`.

Conventions chosen here, each stated because the source leaves it implicit.

* Payoffs. The source gives none. The game is taken to be zero-sum, `+1` to the winner and `-1`
  to the loser, so the value of a state lies in `[-1, 1]`.
* Equations. There is one equation for each state `s`: the value `v s` is the value of the
  one-round matrix game whose entries are `1` (player 1 wins), `-1` (player 2 wins) or `v` of the
  state reached. `IsEquilibrium v σ τ` says this in saddle-point form: in every state `s` the mixed
  moves `σ s` and `τ s` are legal, `σ s` guarantees player 1 at least `v s` against every legal
  mixed move, and `τ s` holds player 1 to at most `v s`.
* Strategies. Both energy levels are known to both players, and a strategy is stationary: a mixed
  move for every state.
* Plays that never end. The source does not say what a play that never ends is worth. No choice
  is made here: the equations involve one round only, and `main` speaks about every solution of
  them with values in `[-1, 1]`.
* Reachability. `Reach σ τ t` means that `t` is reached from `(2, 2)` in finitely many rounds
  along moves that `σ` and `τ` play with positive probability.
* Natural subtraction. A legal move never costs more than the energy available, so the truncated
  subtraction of `ℕ` is exact on every legal move; illegal moves have probability `0`.

Evidence (computer arithmetic, not a proof). Iterating the one-round operator from the constants
`-1` and `+1` brackets every solution with values in `[-1, 1]`. Carried out in exact integer
arithmetic on energies up to 160, the brackets pin every solution down to about `10⁻¹⁵` and show
that in every solution both players gather with positive probability at `(n, n)` for
`2 ≤ n ≤ 159`, so the states `(3, 3), ..., (160, 160)` are reachable. In floating point with
safety margins the same holds up to `n = 639`. The probability of Gather at `(n, n)` decays
roughly like `0.36 / √n` and is never zero; at `(25, 25)` it is `0.07647` (the source reports
7.6403 percent).

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_mo_503445

/-- The three moves available in a round. -/
inductive Move
  | gather
  | attack
  | defend
  deriving DecidableEq

/-- The set of the three moves. -/
def moves : Finset Move :=
  {.gather, .attack, .defend}

/-- The energy a player needs in order to make a move: Gather none, Attack 2, Defend 1. -/
def Move.cost : Move → ℕ
  | .gather => 0
  | .attack => 2
  | .defend => 1

/-- A state of the game: the energy of player 1 and the energy of player 2. -/
abbrev State : Type := ℕ × ℕ

/-- The result of one round: player 1 wins, player 2 wins, or the game goes on from a state. -/
inductive Outcome
  | win₁
  | win₂
  | next (t : State)

/-- The rules: the outcome of a round played in state `s` when player 1 makes the first move
listed and player 2 the second. -/
def outcome (s : State) : Move → Move → Outcome
  | .gather, .gather => .next (s.1 + 1, s.2 + 1)
  | .attack, .attack => .next (s.1 - 2, s.2 - 2)
  | .defend, .defend => .next (s.1 - 1, s.2 - 1)
  | .attack, .gather => .win₁
  | .gather, .attack => .win₂
  | .gather, .defend => .next (s.1 + 1, s.2 - 1)
  | .defend, .gather => .next (s.1 - 1, s.2 + 1)
  | .attack, .defend => .next (s.1 - 2, s.2 - 1)
  | .defend, .attack => .next (s.1 - 1, s.2 - 2)

/-- The payoff to player 1 of a round played in state `s` with moves `i` (player 1) and `j`
(player 2), when continuing from a state `t` is worth `v t`: `1` for a win, `-1` for a loss. -/
def entry (v : State → ℝ) (s : State) (i j : Move) : ℝ :=
  match outcome s i j with
  | .win₁ => 1
  | .win₂ => -1
  | .next t => v t

/-- `p` is a mixed move for a player with energy `e`: a probability distribution on the moves
that gives probability `0` to every move the player cannot afford. -/
def IsMixed (e : ℕ) (p : Move → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ ∑ m ∈ moves, p m = 1 ∧ ∀ m, e < m.cost → p m = 0

/-- The expected payoff to player 1 of a round played in state `s` when player 1 uses the mixed
move `p` and player 2 the mixed move `q`. -/
def expected (v : State → ℝ) (s : State) (p q : Move → ℝ) : ℝ :=
  ∑ i ∈ moves, ∑ j ∈ moves, p i * q j * entry v s i j

/-- `v`, `σ`, `τ` satisfy the equilibrium equations: in every state `s`, `σ s` and `τ s` are
mixed moves of players 1 and 2, `σ s` guarantees player 1 at least `v s` against every mixed move
of player 2, and `τ s` holds player 1 to at most `v s` against every mixed move of player 1. That
is, `v s` is the value of the one-round matrix game at `s` and `σ s`, `τ s` are optimal in it. -/
def IsEquilibrium (v : State → ℝ) (σ τ : State → Move → ℝ) : Prop :=
  ∀ s : State, IsMixed s.1 (σ s) ∧ IsMixed s.2 (τ s) ∧
    (∀ q, IsMixed s.2 q → v s ≤ expected v s (σ s) q) ∧
    (∀ p, IsMixed s.1 p → expected v s p (τ s) ≤ v s)

/-- A solution of the equations of the game: a value function `v` with values in the range
`[-1, 1]` of the payoffs and stationary strategies `σ`, `τ` satisfying the equilibrium
equations. -/
def IsSolution (v : State → ℝ) (σ τ : State → Move → ℝ) : Prop :=
  (∀ s, |v s| ≤ 1) ∧ IsEquilibrium v σ τ

/-- `Reach σ τ t`: the state `t` is reached from the starting position `(2, 2)` in finitely many
rounds in which player 1 makes moves that `σ` plays with positive probability and player 2 makes
moves that `τ` plays with positive probability. -/
inductive Reach (σ τ : State → Move → ℝ) : State → Prop
  | start : Reach σ τ (2, 2)
  | step {s t : State} {i j : Move} :
      Reach σ τ s → 0 < σ s i → 0 < τ s j → outcome s i j = .next t → Reach σ τ t

/-- The equations of the game with infinite energy levels have a solution, and under every
solution the energy levels have no upper bound: from the starting position `(2, 2)`, states in
which player 1 has at least `N` energy, and states in which player 2 has at least `N` energy, are
reached with positive probability, for every `N`. -/
theorem main :
    (∃ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ) ∧
      ∀ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ →
        ∀ N : ℕ, (∃ t, Reach σ τ t ∧ N ≤ t.1) ∧ (∃ t, Reach σ τ t ∧ N ≤ t.2) := by
  sorry

end OMA.S_mo_503445
