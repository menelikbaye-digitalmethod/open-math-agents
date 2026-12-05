import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Convex.Segment
import Mathlib.Logic.Relation

/-!
# Planarization by legal edge rewiring

Source: https://mathoverflow.net/questions/299707/graph-planarization-via-rewiring

A graph is a finite set of unordered, distinct vertex pairs, so it is exactly
a simple undirected graph on the fixed labelled vertex set `Fin n`, including
isolated vertices. One rewiring removes a present edge and inserts an absent
edge sharing an endpoint. Thus every intermediate graph remains simple, with
the same vertices and edge count.

This formalizes the explicit existence question, rather than optimizing the
number of moves. The conclusion supplies a proper straight-line drawing:
vertices are distinct, no other vertex lies on an edge, and two distinct edges
meet only at shared endpoints. This constructive conclusion implies the
requested planarity. We prove it for all graphs under the source edge bound,
including graphs already planar. The bound is written `e + 6 ≤ 3*n` to avoid
natural-number subtraction at small n.
-/

namespace OMA.S_mo_299707

abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}
abbrev Graph (n : ℕ) := Finset (Edge n)

def Adjacent {n : ℕ} (G : Graph n) (a b : Fin n) : Prop :=
  ∃ e ∈ G, e.val = s(a, b)

def Rewire {n : ℕ} (G H : Graph n) : Prop :=
  ∃ e ∈ G, ∃ f ∉ G, (∃ v, v ∈ e.val ∧ v ∈ f.val) ∧
    H = insert f (G.erase e)

def ProperDrawing {n : ℕ} (G : Graph n) (p : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    (∀ a b, Adjacent G a b → ∀ v, p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b) ∧
    (∀ a b c d, Adjacent G a b → Adjacent G c d → s(a, b) ≠ s(c, d) →
      ∀ x, x ∈ segment ℝ (p a) (p b) → x ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v)

theorem main : ∀ (n : ℕ) (G : Graph n), G.card + 6 ≤ 3 * n →
    ∃ H : Graph n, H.card = G.card ∧ Relation.ReflTransGen Rewire G H ∧
      ∃ p : Fin n → ℝ × ℝ, ProperDrawing H p := by
  sorry

end OMA.S_mo_299707
