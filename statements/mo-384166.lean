import Mathlib

/-!
# Closed form for the inverse of a special transition matrix

Source: https://mathoverflow.net/questions/384166
Credit: @joaonevess

> Is there a closed form for $P^{-1}$ where the dependence on $b$ is explicitly seen/tracked?

The posted answer constructs the Krylov matrix $B=[b\mid Ab\mid\cdots\mid A^{N-1}b]$
and gives row $i$ of $P^{-1}$ as $v^T A^i$ for $i=0,\ldots,N-1$, with $v^T$ the
last row of $B^{-1}$. The formula uses $B^{-1}=\operatorname{adj}(B)/\det(B)$ to
exhibit the dependence on $b$ explicitly.

The dimension $N$ is positive since the question specifies the last column.
The hypothesis is precisely that the Krylov vectors span $\mathbb R^N$.
Matrices and rows use zero-based indices. The matrix `tail A j` is
$\sum_{u=0}^{N-1-j} [X^{j+1+u}]\chi_A\,A^u$, so column $j$ of
`transition A b` is the column $f_{j+1}$ of $P$ in the question, including
$f_N=b$ from the leading coefficient of $\chi_A$.
-/

namespace OMA.S_mo_384166

open Matrix Finset

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def krylov {n : ℕ} (A : Square n) (b : Fin n → ℝ) : Square n :=
  Matrix.of fun i j => ((A ^ j.val) *ᵥ b) i

noncomputable def tail {n : ℕ} (A : Square n) (j : ℕ) : Square n :=
  ∑ u ∈ range (n - j), A.charpoly.coeff (j + 1 + u) • A ^ u

noncomputable def transition {n : ℕ} (A : Square n) (b : Fin n → ℝ) : Square n :=
  Matrix.of fun i j => (tail A j.val *ᵥ b) i

noncomputable def inverseFormula {n : ℕ} (A : Square (n + 1)) (b : Fin (n + 1) → ℝ) :
    Square (n + 1) :=
  let B := krylov A b
  Matrix.of fun i j => ((B.det⁻¹ • B.adjugate) * A ^ i.val) (Fin.last n) j

theorem main : ∀ (n : ℕ) (A : Square (n + 1)) (b : Fin (n + 1) → ℝ),
    Submodule.span ℝ (Set.range (fun j : Fin (n + 1) => (A ^ j.val) *ᵥ b)) = ⊤ →
    (transition A b)⁻¹ = inverseFormula A b := by
  sorry

end OMA.S_mo_384166
