import Mathlib

namespace OMA.S_arxiv_2001_08705

open Filter Topology
open scoped BigOperators

structure Position (n k : ℕ) where
  color : Fin n → Option (Fin k)
  moved : Set (Fin n)

def LegalColor {n k : ℕ} (G : SimpleGraph (Fin n)) (pos : Position n k)
    (v : Fin n) (c : Fin k) : Prop :=
  pos.color v ≠ some c ∧ ∀ u, G.Adj v u → pos.color u ≠ some c

/-- Each vertex is played once per round. Completing the round clears
the set of played vertices while keeping their colors. -/
noncomputable def next {n k : ℕ} (pos : Position n k)
    (v : Fin n) (c : Fin k) : Position n k := by
  classical
  let moved := insert v pos.moved
  exact ⟨Function.update pos.color v (some c), if moved = Set.univ then ∅ else moved⟩

/-- A winning region contains the initial position. Alice can move within
it on her turns. On Bob's turns every vertex he may choose has a legal
color, and every legal choice keeps the play within the region. -/
def AliceWins {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ W : Set (Position n k × Bool),
    (⟨fun _ => none, ∅⟩, true) ∈ W ∧
    (∀ pos : Position n k, (pos, true) ∈ W →
      ∃ (v : Fin n) (c : Fin k), v ∉ pos.moved ∧ LegalColor G pos v c ∧
        (next pos v c, false) ∈ W) ∧
    (∀ pos : Position n k, (pos, false) ∈ W → ∀ v : Fin n, v ∉ pos.moved →
      (∃ c : Fin k, LegalColor G pos v c) ∧
      (∀ c : Fin k, LegalColor G pos v c → (next pos v c, true) ∈ W))

/-- Probability of a graph event under independent edge probability `p`. -/
noncomputable def probability (n : ℕ) (p : ℝ)
    (event : SimpleGraph (Fin n) → Prop) : ℝ := by
  classical
  exact (Finset.univ.filter event).sum fun G =>
    let e := G.edgeSet.ncard
    p ^ e * (1 - p) ^ (n.choose 2 - e)

/-- Conjecture 1.3 of Dvořák, Herrman and van Hintum for even orders.
Existence of a winning palette within the bound is equivalent to bounding
the least such palette, the eternal game chromatic number.
Source: https://arxiv.org/html/2001.08705 -/
theorem main :
    ∀ p : ℝ, 0 < p → p < 1 → (∀ r : ℕ, 2 ≤ r → p ≠ 1 / (r : ℝ)) →
      ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun m : ℕ =>
          let n := 2 * (m + 1)
          probability n p fun G =>
            ∃ k : ℕ, (k : ℝ) ≤ (1 - ε) * (p * n / 2) ∧ AliceWins G k)
          atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2001_08705
