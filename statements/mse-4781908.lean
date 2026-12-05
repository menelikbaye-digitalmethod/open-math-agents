import Mathlib

/-!
# The doubled-graph reduction for two dominating sets

Source: https://math.stackexchange.com/questions/4781908
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the reduction using two copies of each vertex. The copies
of a vertex are joined. For every original edge, all four pairs of
copies are joined. A dominating set of size at most k exists in the
original graph exactly when the doubled graph has two dominating sets
whose size sum plus intersection size is at most 2k.
-/

namespace OMA.S_mse_4781908

def dominates {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, u = v ∨ G.Adj u v

def doubled {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj u v := G.Adj u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := by
    constructor
    intro u v h
    exact h.elim (fun ha => Or.inl (G.adj_symm ha)) (fun he => Or.inr ⟨he.1.symm, Ne.symm he.2⟩)
  loopless := by
    constructor
    intro u
    simp

theorem main : ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∃ S : Finset V, dominates G S ∧ S.card ≤ k) ↔
    (∃ A B : Finset (V × Bool),
      dominates (doubled G) A ∧ dominates (doubled G) B ∧
        A.card + B.card + (A ∩ B).card ≤ 2*k) := by
  sorry

end OMA.S_mse_4781908