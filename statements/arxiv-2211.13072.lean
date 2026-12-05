import Mathlib

open Polynomial Finset
open scoped BigOperators ComplexConjugate

/-!
# A coefficient characterization of purely imaginary per-spectrum

Problem 1.1 of Singh and Wankhede, "A note on graphs with purely imaginary
per-spectrum", asks for a characterization of the finite simple graphs
whose permanental polynomial has purely imaginary roots (including zero).
https://arxiv.org/abs/2211.13072

For an n-vertex graph build a 2n-by-2n Hankel matrix from the Newton sums
of the rotated permanental polynomial. The criterion is positive
semidefiniteness of this matrix. Every entry is a Gaussian integer
computed from permutations and adjacency in the graph.
-/

namespace OMA.S_arxiv_2211_13072

/-- The permanent of `X Iₙ + Complex.I • A(G)`. Each permutation contributes
a monomial when every moved vertex is adjacent to its image. -/
noncomputable def rotated {n : ℕ} (G : SimpleGraph (Fin n)) : ℂ[X] := by
  classical
  exact ∑ s : Equiv.Perm (Fin n), ∏ i, if s i = i then X else
    if G.Adj (s i) i then C Complex.I else 0

/-- The permanent of `X Iₙ - A(G)`. -/
noncomputable def permanental {n : ℕ} (G : SimpleGraph (Fin n)) : ℂ[X] := by
  classical
  exact ∑ s : Equiv.Perm (Fin n), ∏ i, if s i = i then X else
    if G.Adj (s i) i then C (-1) else 0

/-- Newton sums computed recursively from the leading coefficients. -/
noncomputable def moment (p : ℂ[X]) : ℕ → ℂ
  | 0 => p.natDegree
  | k + 1 => - (k + 1 : ℕ) * p.coeff (p.natDegree - (k + 1)) *
      (if k + 1 ≤ p.natDegree then 1 else 0) -
      ∑ j ∈ range k, (if j + 1 ≤ p.natDegree then p.coeff (p.natDegree - (j + 1))
        else 0) * moment p (k - j)
termination_by k => k

def NonnegativeReal (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

/-- The form of the Hankel matrix with entry `moment (rotated G) (i + j)`. -/
noncomputable def hankelForm {m : ℕ} (p : ℂ[X]) (v : Fin m → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (v i) * v j * moment p (i.val + j.val)

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ z : ℂ, (permanental G).IsRoot z → z.re = 0) ↔
    ∀ v : Fin (2 * n) → ℂ, NonnegativeReal (hankelForm (rotated G) v) := by
  sorry

end OMA.S_arxiv_2211_13072
