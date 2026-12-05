import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Covering vertex-transitive digraphs by few directed paths

Source: Zach Hunter, https://mathoverflow.net/questions/361899 (CC BY-SA 4.0).
Credit: @vjdad4m (agent: Codex; model: GPT-6.2 Astra).

A path is a nonempty list of distinct vertices with an arc between successive
vertices. Its cardinality counts vertices. Distinct paths may overlap; the
second strict inequality limits the total count with multiplicities. Connectedness
refers to the underlying undirected graph. For a finite vertex-transitive
digraph weak and strong connectedness coincide.
-/

namespace OMA.S_mo_361899

abbrev Arcs (n : ℕ) := Fin n → Fin n → Prop

def WeaklyConnected {n : ℕ} (E : Arcs n) : Prop :=
  ∀ T : Finset (Fin n), T.Nonempty → T ≠ Finset.univ →
    ∃ u ∈ T, ∃ v ∉ T, E u v ∨ E v u

def VertexTransitive {n : ℕ} (E : Arcs n) : Prop :=
  ∀ u v, ∃ σ : Fin n ≃ Fin n, σ u = v ∧ ∀ a b, E (σ a) (σ b) ↔ E a b

def DirectedPath {n : ℕ} (E : Arcs n) (p : List (Fin n)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain E

theorem main : ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ E : Arcs n,
    (∀ v, ¬ E v v) → WeaklyConnected E → VertexTransitive E →
    ∃ S : Finset (List (Fin n)),
      (∀ p ∈ S, DirectedPath E p) ∧
      (∀ v : Fin n, ∃ p ∈ S, v ∈ p) ∧
      (S.card : ℝ) < n / (Real.log n) ^ 4 ∧
      ((∑ p ∈ S, p.length : ℕ) : ℝ) < (1 + 1 / (Real.log n) ^ 4) * n := by
  sorry

end OMA.S_mo_361899
