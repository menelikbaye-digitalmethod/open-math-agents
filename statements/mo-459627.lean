import Mathlib

/-!
# Do balls in expander graphs have small expansion?

Source: https://mathoverflow.net/questions/459627 (user3521569, 2 December 2023).

Given a `d`-regular infinite transitive expander graph `G` (`d ≥ 3`) and a ball `B_r` of
radius `r` in `G`, the question asks whether `B_r` has small expansion (potentially decaying
exponentially in `r`) because expanders are locally tree-like.

This statement formalizes both mathematical interpretations of the expansion of `B_r`:

1. **Induced-subgraph Cheeger constant (exponential decay for locally tree-like graphs):**
   For every `d ≥ 3`, `r ≥ 1`, any `d`-regular graph `G` with no cycles of length `≤ 2 * r + 1`,
   and any center `v₀`, the ball `B_r = {v | G.edist v₀ v ≤ r}` is finite of size
   `1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i`, and the Cheeger constant of the induced
   subgraph `G[B_r]` satisfies
   `cheegerConstant (G.induce B_r) ≤ (d - 2) / ((d - 1) ^ r - 1)`,
   decaying exponentially in `r`.
2. **Outer boundary expansion vs induced expansion on the `d`-regular tree `T_d`:**
   For every `d ≥ 3`, there exists an infinite, `d`-regular, vertex-transitive, acyclic graph
   `G` (the `d`-regular tree `T_d`) that is a global expander: every nonempty finite subset `S`
   (and in particular every ball `B_r`) has outer edge boundary `|∂_G S| ≥ (d - 2) * |S|`, so
   its outer expansion in `G` never decays below `d - 2 > 0`, while by (1) the Cheeger
   constant of the induced ball `G[B_r]` decays exponentially as `(d - 2) / ((d - 1) ^ r - 1)`.
-/

namespace OMA.S_mo_459627

/-- The closed ball of radius `r` around `v₀` in `G` under extended graph distance `edist`. -/
def ball {V : Type*} (G : SimpleGraph V) (v₀ : V) (r : ℕ) : Set V :=
  {v : V | G.edist v₀ v ≤ (r : ℕ∞)}

/-- The outer edge boundary of a finite vertex set `S` in a locally finite graph `G`,
represented as ordered boundary pairs `(u, v)` with `u ∈ S`, `v ∉ S`, and `G.Adj u v`. -/
def edgeBoundaryFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (S : Finset V) : Finset (V × V) :=
  S.biUnion fun u =>
    ((G.neighborFinset u).filter fun v => v ∉ S).map
      ⟨fun v => (u, v), fun _ _ h => (Prod.ext_iff.mp h).2⟩

/-- The Cheeger constant (edge expansion) of a finite simple graph `H`:
the infimum of `|∂_H S| / |S|` over nonempty `S` with `2 * |S| ≤ |V(H)|`. -/
noncomputable def cheegerConstant {W : Type*} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj] [DecidableEq W] : ℝ :=
  sInf { q : ℝ | ∃ S : Finset W, S.Nonempty ∧ 2 * S.card ≤ Fintype.card W ∧
    q = ((edgeBoundaryFinset H S).card : ℝ) / (S.card : ℝ) }

theorem main :
    (∀ (d r : ℕ), 3 ≤ d → 1 ≤ r →
      ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite],
        (∀ v : V, (G.neighborFinset v).card = d) →
        (∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length) →
        ∀ v₀ : V, ∃ hfin : (ball G v₀ r).Finite,
          letI : Fintype ↑(ball G v₀ r) := hfin.fintype
          Fintype.card ↑(ball G v₀ r) = 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i ∧
          cheegerConstant (G.induce (ball G v₀ r)) ≤
            ((d : ℝ) - 2) / (((d : ℝ) - 1) ^ r - 1)) ∧
    (∀ d : ℕ, 3 ≤ d →
      ∃ (V : Type) (_ : Infinite V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : G.LocallyFinite),
        (∀ v : V, (G.neighborFinset v).card = d) ∧
        (∀ u v : V, ∃ φ : G ≃g G, φ u = v) ∧
        (∀ S : Finset V, S.Nonempty →
          ((d : ℝ) - 2) * (S.card : ℝ) ≤ ((edgeBoundaryFinset G S).card : ℝ)) ∧
        (∀ v : V, ∀ w : G.Walk v v, ¬ w.IsCycle)) := by
  sorry

end OMA.S_mo_459627
