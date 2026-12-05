import Mathlib

/-!
# Path-induced trees in graphs of large chromatic number (Gyárfás–Sumner note)

Source: https://arxiv.org/abs/2302.08922
Credit: @max-otc

Claim: for every finite tree T and every t ≥ 1 there is c such that every graph G with no clique of
size t and which is not c-colourable contains a subgraph H isomorphic to T (an injective
homomorphism f from T) with a vertex r such that every path of H starting at r maps to an induced path of G.
Conventions: T is a simple graph on Fin n that is a tree; G ranges over graphs on any vertex type in Type.
The path condition: for every path p in T starting at r, and positions i < j on p, the images of
p.getVert i and p.getVert j are adjacent in G only if j = i + 1.
Not stated here: the open Gyárfás–Sumner conjecture (induced copy of T).
-/

namespace OMA.S_arxiv_2302_08922

/-- Main claim: path-induced copies of trees exist in K_t-free graphs of large chromatic number. -/
theorem main : ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → ∀ t : ℕ, 1 ≤ t →
    ∃ c : ℕ, ∀ (V : Type) (G : SimpleGraph V), G.CliqueFree t → ¬ G.Colorable c →
      ∃ f : Fin n → V, Function.Injective f ∧ (∀ a b, T.Adj a b → G.Adj (f a) (f b)) ∧
        ∃ r : Fin n, ∀ (v : Fin n) (p : T.Walk r v), p.IsPath →
          ∀ i j : ℕ, i < j → j ≤ p.length →
            G.Adj (f (p.getVert i)) (f (p.getVert j)) → j = i + 1 := by
  sorry

end OMA.S_arxiv_2302_08922
