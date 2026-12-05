import Mathlib

/-!
# Leaf probabilities determine a binary tree

Source: https://arxiv.org/abs/2310.09184

Erkko Lehtonen and Tamás Waldhauser, *Associativity Conditions for Linear
Quasigroups and Equivalence Relations on Binary Trees*, Proposition 3.8 (v2).
The lists record the weights of the leaves from left to right. Multiplying
by (p) or (1-p) at each branch computes the paper's
(p^{\lambda_T(i)}(1-p)^{\rho_T(i)}) at leaf (i).
-/

namespace OMA.S_arxiv_2310_09184

inductive Tree where
  | leaf
  | fork (left right : Tree)

def weights (p : ℝ) : Tree → List ℝ
  | .leaf => [1]
  | .fork l r => (weights p l).map (p * ·) ++ (weights p r).map ((1 - p) * ·)

theorem main : ∀ (p : ℝ), 0 < p → p < 1 → ∀ T U : Tree,
    weights p T = weights p U ↔ T = U := by sorry

end OMA.S_arxiv_2310_09184
