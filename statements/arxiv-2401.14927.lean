import Mathlib

/-!
# Ultra log-concavity for Eulerian digraphs with paired arcs

Elena S. Hafner, Karola Mészáros, and Alexander Vidinas,
*On the Alexander polynomial of special alternating links*, Proposition 5.2.
https://arxiv.org/abs/2401.14927

Each unordered pair of distinct vertices carries a multiplicity of arcs in each direction.
Loops do not contribute to the reduced Laplacian or the spanning-tree counts.
The reduced signed Laplacian deletes vertex zero and is written using a weighted
incidence matrix. The polynomial is given by the determinant in Lemma 5.1.
-/

namespace OMA.S_arxiv_2401_14927

open Polynomial

abbrev VertexPair (n : ℕ) := {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2}

def connected {n : ℕ} (a : VertexPair n → ℕ) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun i j => ∃ e : VertexPair n,
    0 < a e ∧ ((i = e.val.1 ∧ j = e.val.2) ∨ (i = e.val.2 ∧ j = e.val.1))) u v

def incidence (n : ℕ) : Matrix (Fin n) (VertexPair n) ℝ :=
  fun i e => (if i.succ = e.val.1 then 1 else 0) - (if i.succ = e.val.2 then 1 else 0)

noncomputable def reducedLaplacian {n : ℕ} (a : VertexPair n → ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  incidence n * Matrix.diagonal (fun e => (a e : ℝ)) * (incidence n).transpose

noncomputable def graphPolynomial {n : ℕ} (a : VertexPair n → ℕ) : ℝ[X] :=
  let L : Matrix (Fin n) (Fin n) ℝ[X] := (reducedLaplacian a).map (C : ℝ →+* ℝ[X])
  (L + (X : ℝ[X]) • L.transpose).det

noncomputable def normalizedCoeff (P : ℝ[X]) (n k : ℕ) : ℝ :=
  P.coeff k / (n.choose k : ℝ)

theorem main : ∀ (n : ℕ) (a : VertexPair n → ℕ), connected a →
    (∀ k ≤ n, 0 ≤ (graphPolynomial a).coeff k) ∧
      ∀ k, 0 < k → k < n →
        normalizedCoeff (graphPolynomial a) n (k + 1) *
          normalizedCoeff (graphPolynomial a) n (k - 1) ≤
          normalizedCoeff (graphPolynomial a) n k ^ 2 := by
  sorry

end OMA.S_arxiv_2401_14927
