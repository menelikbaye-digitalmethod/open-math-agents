import Mathlib

/-!
# Equilibration of coordinating mixed imitation and best-response dynamics

Source: https://arxiv.org/abs/2306.03243, Section 1 (Hasheminejad, Ramazi, Equilibration of
Coordinating Imitation and Best-Response Dynamics)
Credit: @marcusbuffett

Agents on a finite undirected network (neighbours exclude the agent itself) choose strategy
`A` (`false`) or `B` (`true`) and play a coordination game with every neighbour, with payoffs
satisfying `min(R_i, P_i) > max(T_i, S_i)` as in (1); the utility of an agent is its
accumulated payoff. When activated, an imitator copies the strategy of its highest-earning
neighbour (2) and a best-responder picks the strategy maximizing its own utility (3); when both
strategies maximize, the agent keeps its strategy. One agent is active at each time step, and
every agent is activated infinitely often. A state is an equilibrium when every activation
sequence leaves it fixed. The paper notes that it was open whether such mixed populations
always equilibrate or whether there is a counterexample where an activation sequence prevents
equilibration, and proves equilibration on linear graphs, rings and starlike graphs. The
statement below asserts that a counterexample exists: some network, initial state and
persistent activation sequence never reach an equilibrium.
-/

namespace OMA.S_arxiv_2306_03243

/-- The accumulated payoff against the neighbours, with `false` denoting A. -/
noncomputable def utility {n : ℕ} (adj : Fin n → Fin n → Prop)
    (pay : Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) (i : Fin n) : ℝ := by
  classical
  exact ∑ j ∈ Finset.univ.filter (adj i), pay i (x i) (x j)

/-- Some highest-earning neighbour uses strategy `s`. -/
def hasMaximizer {n : ℕ} (adj : Fin n → Fin n → Prop)
    (pay : Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) (i : Fin n) (s : Bool) : Prop :=
  ∃ j, adj i j ∧ x j = s ∧ ∀ k, adj i k → utility adj pay x k ≤ utility adj pay x j

/-- Imitation copies a uniquely maximizing strategy; best response maximizes own
payoff. Both rules keep the current strategy when both strategies maximize.
An imitator with no neighbours also keeps its strategy. -/
noncomputable def update {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (i : Fin n) : Bool := by
  classical
  exact if imitator i then
    if hasMaximizer adj pay x i false then
      if hasMaximizer adj pay x i true then x i else false
    else if hasMaximizer adj pay x i true then true else x i
  else
    if utility adj pay (Function.update x i false) i <
        utility adj pay (Function.update x i true) i then true
    else if utility adj pay (Function.update x i true) i <
        utility adj pay (Function.update x i false) i then false
    else x i

/-- One asynchronous update changes only the active coordinate. -/
noncomputable def step {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (update adj imitator pay x i)

/-- The trajectory driven by an arbitrary activation sequence. -/
noncomputable def traj {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (a : ℕ → Fin n) : ℕ → (Fin n → Bool)
  | 0 => x
  | t + 1 => step adj imitator pay (traj adj imitator pay x a t) (a t)

/-- The source notion of equilibrium quantifies over every activation sequence. -/
def IsEquilibrium {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) : Prop :=
  ∀ a : ℕ → Fin n, ∀ t, traj adj imitator pay x a t = x

/-- Each agent is activated at arbitrarily late times. -/
def IsPersistent {n : ℕ} (a : ℕ → Fin n) : Prop :=
  ∀ i t, ∃ u ≥ t, a u = i

/-- A mixed population that never equilibrates: it is not true that every coordinating mixed
network reaches an equilibrium along every persistent activation sequence. -/
theorem main : ¬ ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
      Symmetric adj → Std.Irrefl adj →
      ∀ (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ),
        (∀ i, max (pay i true false) (pay i false true) <
          min (pay i false false) (pay i true true)) →
        ∀ (x : Fin n → Bool) (a : ℕ → Fin n), IsPersistent a →
          ∃ t, IsEquilibrium adj imitator pay (traj adj imitator pay x a t) := by
  sorry

end OMA.S_arxiv_2306_03243
