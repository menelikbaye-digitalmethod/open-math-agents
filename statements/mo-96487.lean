import Mathlib

/-!
# Edge Colorings of Directed Graphs which Respect an Involution

Source: https://mathoverflow.net/questions/96487
Problem on MathOverflow (CC BY-SA 3.0).

Given a finite simple graph G = (V, E) and a color set C equipped with an
involution phi : C -> C, an involution-respecting proper directed edge coloring
assigns a color f(u, v) in C to every ordered adjacent pair (u, v) such that:
- f(v, u) = phi(f(u, v)) for every edge {u, v},
- edges sharing a tail receive distinct colors,
- edges sharing a head receive distinct colors.

We prove the sharp Vizing-type theorem for fixed-point-free cyclic-group
involutions:
1. Every finite simple graph G of maximum degree at most Delta admits an
   involution-respecting proper directed edge coloring using the
   2 * ((Delta + 1) / 2) <= Delta + 1 nonzero elements of ZMod (2 * m + 1)
   (where m = (Delta + 1) / 2) under negation x |-> -x.
2. Conversely, for any finite color set C with an involution phi, if G admits
   an involution-respecting coloring by (C, phi), then G.degree v <= |C| for
   every vertex v; moreover, if phi is fixed-point-free, then |C| is even and
   2 * ((G.degree v + 1) / 2) <= |C| for every vertex v.
-/

open SimpleGraph

namespace OMA.S_mo_96487

/-- An involution-respecting proper directed edge coloring of a simple graph G
by a color set C with involution phi. -/
structure InvolutionColoring {V C : Type*} (G : SimpleGraph V) (φ : C → C) where
  color : ∀ u v : V, G.Adj u v → C
  symm : ∀ u v (h : G.Adj u v), color v u ((G.adj_comm u v).mp h) = φ (color u v h)
  tail_inj : ∀ u v₁ v₂ (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂),
    color u v₁ h₁ = color u v₂ h₂ → v₁ = v₂
  head_inj : ∀ u₁ u₂ v (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v),
    color u₁ v h₁ = color u₂ v h₂ → u₁ = u₂

/-- Negation on the nonzero elements of ZMod n. -/
def nzNeg (n : ℕ) (x : { z : ZMod n // z ≠ 0 }) : { z : ZMod n // z ≠ 0 } :=
  ⟨-x.1, neg_ne_zero.mpr x.2⟩

theorem main :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Δ : ℕ), (∀ v : V, G.degree v ≤ Δ) →
      let m := (Δ + 1) / 2
      2 * m ≤ Δ + 1 ∧
      Fintype.card { z : ZMod (2 * m + 1) // z ≠ 0 } = 2 * m ∧
      Function.Involutive (nzNeg (2 * m + 1)) ∧
      (∀ c : { z : ZMod (2 * m + 1) // z ≠ 0 }, nzNeg (2 * m + 1) c ≠ c) ∧
      Nonempty (InvolutionColoring G (nzNeg (2 * m + 1)))) ∧
    (∀ {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
      (G : SimpleGraph V) [DecidableRel G.Adj] (φ : C → C),
      Function.Involutive φ →
      Nonempty (InvolutionColoring G φ) →
      (∀ v : V, G.degree v ≤ Fintype.card C) ∧
      ((∀ c : C, φ c ≠ c) →
        Even (Fintype.card C) ∧ ∀ v : V, 2 * ((G.degree v + 1) / 2) ≤ Fintype.card C)) := by
  sorry

end OMA.S_mo_96487
