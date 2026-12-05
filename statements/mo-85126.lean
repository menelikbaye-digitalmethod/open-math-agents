import Mathlib

/-!
# Lower bound on chromatic number via adjacency spectrum

Source: https://mathoverflow.net/questions/85126

Credit: @max-otc

Claim: for every finite simple graph G, 1 + Splus(G) divided by Sminus(G) is at most chi(G), where Splus and Sminus are the sums of squares of the positive and negative eigenvalues (with multiplicity) of the adjacency matrix. This was later proved by Ando and Lin.
Conventions: the vertex type is finite and nonempty. The bound is stated as: for every n such that G is n-colorable, 1 + Splus / Sminus ≤ n, which is equivalent to the bound by chi(G). Division is Lean division, so an edgeless graph gives 1 + 0 ≤ chi = 1.
Not stated here: the second inequality from the update (with Sminus over Splus).
-/

namespace OMA.S_mo_85126

/-- Sum of squares of the positive eigenvalues of a Hermitian real matrix. -/
noncomputable def posSq {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) : ℝ :=
  ∑ i, if 0 < hA.eigenvalues i then hA.eigenvalues i ^ 2 else 0

/-- Sum of squares of the negative eigenvalues of a Hermitian real matrix. -/
noncomputable def negSq {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) : ℝ :=
  ∑ i, if hA.eigenvalues i < 0 then hA.eigenvalues i ^ 2 else 0

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : (G.adjMatrix ℝ).IsHermitian) (n : ℕ),
    G.Colorable n →
    1 + posSq (G.adjMatrix ℝ) hA / negSq (G.adjMatrix ℝ) hA ≤ (n : ℝ) := by
  sorry

end OMA.S_mo_85126
