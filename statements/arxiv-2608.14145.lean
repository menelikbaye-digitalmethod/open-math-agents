import Mathlib

/-!
# Symmetrization of a Mestre-symmetric matrix

Source: https://arxiv.org/abs/2608.14145 (Hung Dang, *The Richelot isogeny graph and paramodular
forms of weight 3: Atkin–Lehner signs and certified spectra*, Section 3 (Richelot–Brandt setting
and normalizations), subsection The dictionary and the Mestre symmetry, Lemma (lem:mestre))

> Lemma. Let M be a real h×h matrix, let e_1, …, e_h > 0 satisfy (eq:mestre), and set
> D = diag(e_i). Then
> (a) S := D^{−1/2} M D^{1/2} is symmetric;
> (b) Mᵀ = D^{−1} M D;
> (c) charp(M) = charp(S), so M is diagonalizable with real spectrum;
> (d) M is self-adjoint for ⟨u, v⟩ = ∑_i u_i v_i / e_i.
> Conversely, each of (a) and (d) is equivalent to (eq:mestre). Moreover, the symmetrized support
> {(i, j) : S_ij > 0} is exactly the undirected edge set of G_p: S_ij > 0 ⟺ M_ij > 0 ⟺ M_ji > 0.

where (eq:mestre) is the Mestre symmetry e_j M_ij = e_i M_ji for all i, j.

What is stated: the whole lemma for an arbitrary real h×h matrix M and positive weights e (the
lemma is purely linear-algebraic): under the Mestre symmetry, (a), (b), (c) (both the equality of
characteristic polynomials and the diagonalizability over ℝ, i.e. M = P diag(d) P⁻¹ with P a real
invertible matrix and d real), (d), and the support statement S_ij > 0 ⟺ M_ij > 0 ⟺ M_ji > 0; and,
without assuming the Mestre symmetry, (a) ⟺ (eq:mestre) and (d) ⟺ (eq:mestre). The phrase
“the undirected edge set of G_p” is not formalized (G_p is the paper's isogeny graph, whose edges
are by definition the pairs with M_ij > 0); only the displayed equivalences are stated.

Conventions: matrices are `Matrix (Fin h) (Fin h) ℝ`; D^{1/2} = diag(√e_i) and D = diag(e_i),
D^{−1}, D^{−1/2} are the matrix inverses (`⁻¹`) of these diagonal matrices; charp is
`Matrix.charpoly`; symmetric means `Sᵀ = S`; M u is `M *ᵥ u`.
-/

namespace OMA.S_arxiv_2608_14145

open Matrix

/-- The Mestre symmetry (eq:mestre): e_j M_ij = e_i M_ji for all i, j. -/
def Mestre {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) : Prop :=
  ∀ i j, e j * M i j = e i * M j i

/-- D^{1/2} = diag(√e_i). -/
noncomputable def Dhalf {h : ℕ} (e : Fin h → ℝ) : Matrix (Fin h) (Fin h) ℝ :=
  diagonal fun i => Real.sqrt (e i)

/-- S := D^{−1/2} M D^{1/2}. -/
noncomputable def S {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) :
    Matrix (Fin h) (Fin h) ℝ :=
  (Dhalf e)⁻¹ * M * Dhalf e

/-- The weighted inner product ⟨u, v⟩ = ∑_i u_i v_i / e_i. -/
noncomputable def ip {h : ℕ} (e : Fin h → ℝ) (u v : Fin h → ℝ) : ℝ :=
  ∑ i, u i * v i / e i

/-- M is self-adjoint for the weighted inner product. -/
def SelfAdj {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ) : Prop :=
  ∀ u v : Fin h → ℝ, ip e (M *ᵥ u) v = ip e u (M *ᵥ v)

theorem main : ∀ (h : ℕ) (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ), (∀ i, 0 < e i) →
    (Mestre M e →
      (S M e)ᵀ = S M e ∧
      Mᵀ = (diagonal e)⁻¹ * M * diagonal e ∧
      (M.charpoly = (S M e).charpoly ∧
        ∃ P : Matrix (Fin h) (Fin h) ℝ, IsUnit P ∧ ∃ d : Fin h → ℝ, M = P * diagonal d * P⁻¹) ∧
      SelfAdj M e ∧
      (∀ i j, (0 < S M e i j ↔ 0 < M i j) ∧ (0 < M i j ↔ 0 < M j i))) ∧
    ((S M e)ᵀ = S M e ↔ Mestre M e) ∧
    (SelfAdj M e ↔ Mestre M e) := by
  sorry

end OMA.S_arxiv_2608_14145
