import Mathlib

/-!
# Vertex counts in a floor diagram

Hülya Argüz and Pierrick Bousseau, *BPS polynomials and Welschinger invariants*, Lemma 4.7.
https://arxiv.org/abs/2506.02770

The vertices of a floor diagram have divergence two or four. The number with divergence
two plus twice the number with divergence four equals the degree of the diagram.
The lemma places no restriction on the first Betti number.
-/

namespace OMA.S_arxiv_2506_02770

open scoped BigOperators

structure WeightedDiagram (V E L : Type*) where
  source : E → V
  target : E → V
  legVertex : L → V
  edgeWeight : E → ℕ
  legWeight : L → ℕ

def incoming {A V : Type*} [Fintype A] [DecidableEq V]
    (endpoint : A → V) (weight : A → ℕ) (v : V) : ℤ :=
  ∑ a : A, if endpoint a = v then (weight a : ℤ) else 0

def divergence {V E L : Type*} [DecidableEq V] [Fintype E] [Fintype L]
    (G : WeightedDiagram V E L) (v : V) : ℤ :=
  incoming G.target G.edgeWeight v + incoming G.legVertex G.legWeight v -
    incoming G.source G.edgeWeight v

def IsFloorDiagram {V E L : Type*} [DecidableEq V] [Fintype E] [Fintype L]
    (G : WeightedDiagram V E L) (d : ℕ) : Prop :=
  (0 < d) ∧ (∀ e, 0 < G.edgeWeight e) ∧ (∀ l, 0 < G.legWeight l) ∧
    (∀ v, ¬ Relation.TransGen (fun u w => ∃ e, G.source e = u ∧ G.target e = w) v v) ∧
    (∑ l : L, G.legWeight l) = 2 * d ∧
    (∀ v, divergence G v = 2 ∨ divergence G v = 4) ∧
    (∀ v, divergence G v = 2 → ∀ e, G.source e ≠ v)

theorem main : ∀ {V E L : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype L]
    (G : WeightedDiagram V E L) (d : ℕ) (hG : IsFloorDiagram G d),
    (Finset.univ.filter (fun v => divergence G v = 2)).card +
      2 * (Finset.univ.filter (fun v => divergence G v = 4)).card = d := by
  sorry

end OMA.S_arxiv_2506_02770
