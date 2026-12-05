import Mathlib

/-!
# Analysis of the Laplacian of a random bipartite graph

Source: https://mathoverflow.net/questions/212657

Question (quoted): "I have an undirected weighted complete bipartite graph $G = (V_1, V_2, E)$,
with $\vert V_1 \vert = n_1$, $\vert V_2 \vert = n_2$, $n_1 + n_2 \equiv n$. [...] The edge
weights of $G$ can be represented by a (random) matrix $S \in \mathbb{R}_+^{n_1 \times n_2}$
[...] $L = \begin{pmatrix} D_1 & -S\\ -S^\top & D_2 \end{pmatrix}$ [...] the resistance
distance between $v_i$ and $v_j$ can be expressed as follows:
$r_{ij} = L^{\dagger}_{ii} + L^{\dagger}_{jj} - 2L^{\dagger}_{ij}$, where $L^{\dagger}$ is the
Moore-Penrose pseudoinverse of the Laplacian, which can be expressed as
$L^{\dagger} = (L + \frac{1}{n}J)^{-1} - \frac{1}{n}J$ [...] Given a set $\{r_{ij}\}$ for $G$,
I want to resolve the above system of equations for the unknown variables $\{s_{kl}\}$.
Q1: Is it possible to show that there exists a (non-)unique solution?"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* The vertex set is `Fin n1 ⊕ Fin n2` (`V_1` then `V_2`), the weights are a real matrix
  `S : Matrix (Fin n1) (Fin n2) ℝ`, and `lap S` is the asker's block Laplacian
  `fromBlocks D_1 (-S) (-Sᵀ) D_2` with `D_1`, `D_2` the diagonal matrices of row and column
  sums of `S`.
* The pseudoinverse is taken with the asker's own formula
  `Ldag S = (lap S + (1/n) J)⁻¹ - (1/n) J`, `n = n1 + n2`, `J` the all-ones matrix, using
  Mathlib's matrix inverse. (For a connected graph this is the Moore-Penrose pseudoinverse.)
* `resist S u v = Ldag S u u + Ldag S v v - 2 Ldag S u v` is the asker's resistance formula.
* Q1 is read as being about the full set `{r_ij}` of all pairwise resistances (the
  underdetermined case is Q2, which is not formalized). Existence of a solution is trivial
  (the true `S` is one), so the content of Q1 is uniqueness: two strictly positive weight
  matrices with the same resistances for all pairs of vertices coincide.
* Randomness and the bounds `e_min`, `e_max` play no role in uniqueness; only positivity of
  the weights is assumed, which makes the statement stronger.
-/

open Matrix

namespace OMA.S_mo_212657

variable {n1 n2 : ℕ}

/-- The all-ones matrix `J` on the vertex set `V_1 ⊕ V_2`. -/
def J (n1 n2 : ℕ) : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ := Matrix.of fun _ _ => 1

/-- The Laplacian of the weighted complete bipartite graph with weight matrix `S`:
`[[D_1, -S], [-Sᵀ, D_2]]`, with `D_1`, `D_2` the diagonal matrices of row and column sums. -/
def lap (S : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i => ∑ j, S i j) (-S) (-Sᵀ)
    (Matrix.diagonal fun j => ∑ i, S i j)

/-- The asker's formula for the pseudoinverse: `L† = (L + J/n)⁻¹ - J/n`, `n = n1 + n2`. -/
noncomputable def Ldag (S : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ :=
  (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ - (1 / (n1 + n2 : ℝ)) • J n1 n2

/-- Resistance distance `r_uv = L†_uu + L†_vv - 2 L†_uv`. -/
noncomputable def resist (S : Matrix (Fin n1) (Fin n2) ℝ) (u v : Fin n1 ⊕ Fin n2) : ℝ :=
  Ldag S u u + Ldag S v v - 2 * Ldag S u v

/-- Q1 (uniqueness): the full set of pairwise resistances determines the positive edge
weights of the complete bipartite graph. -/
theorem main : ∀ (n1 n2 : ℕ) (S S' : Matrix (Fin n1) (Fin n2) ℝ),
    (∀ i j, 0 < S i j) → (∀ i j, 0 < S' i j) →
    (∀ u v, resist S u v = resist S' u v) → S = S' := by
  sorry

end OMA.S_mo_212657
