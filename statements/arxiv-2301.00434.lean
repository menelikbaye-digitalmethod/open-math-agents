import Mathlib

/-!
# The dominating-set bound for cop pebbling

Source: Nancy Clarke, Joshua Forkin, and Glenn Hurlbert, *Cops and Robbers Pebbling
in Graphs*, https://arxiv.org/abs/2301.00434v5, Theorem 4 and Section 1.1.

A cop pebbling step consumes two cops at its origin and creates one at its
destination. The cops see the robber before taking their turn. The robber may
stay or move to a neighbor after the cops take their turn. Capturing the robber
within some finite number of turns is enough to win.
-/

namespace OMA.S_arxiv_2301_00434

variable {V : Type} [Fintype V]

/-- A turn records the number of pebbling steps on each ordered pair of vertices.
Each cop used in a step is present at the beginning of the turn. -/
def CopTurn (G : SimpleGraph V) (C D : V → ℕ) : Prop :=
  ∃ moves : V → V → ℕ,
    (∃ u v, 0 < moves u v) ∧
    (∀ u v, 0 < moves u v → G.Adj u v) ∧
    (∀ u, 2 * (∑ v, moves u v) ≤ C u) ∧
    ∀ u, D u = C u - 2 * (∑ v, moves u v) + ∑ v, moves v u

/-- Winning with at most the given number of remaining cop turns. -/
def CapturesWithin (G : SimpleGraph V) : ℕ → (V → ℕ) → V → Prop
  | 0, C, r => 0 < C r
  | t + 1, C, r =>
      0 < C r ∨ ∃ D, CopTurn G C D ∧
        (0 < D r ∨ ∀ r', (r' = r ∨ G.Adj r r') → CapturesWithin G t D r')

/-- The upper-bound formulation of the cop pebbling number. -/
def CanWinWithAtMost (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ C : V → ℕ, (∑ v, C v) ≤ k ∧ ∀ r, ∃ t, CapturesWithin G t C r

/-- Every vertex outside the set has a neighbor in the set. -/
def Dominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ r, r ∉ S → ∃ u ∈ S, G.Adj u r

/-- Theorem 4. The second assertion applies to every dominating set, in
particular one of minimum cardinality. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → 2 ≤ Fintype.card V →
      (∀ S S' : Finset V, Dominating G S → S' ⊆ S →
        (∀ r, r ∉ S → ∃ u ∈ S', G.Adj u r) →
        CanWinWithAtMost G (S.card + S'.card)) ∧
      (∀ S : Finset V, Dominating G S → CanWinWithAtMost G (2 * S.card)) := by
  sorry

end OMA.S_arxiv_2301_00434
