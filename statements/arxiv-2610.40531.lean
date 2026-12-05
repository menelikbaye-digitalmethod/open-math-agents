import Mathlib

/-!
# Exact identities of the degree-preserving hollow spectral reconstruction

Source: https://arxiv.org/abs/2610.40531 (Zhixin Zhou, Rate-Optimal Spectral Likelihood-Ratio
Clustering in Stochastic Block Models; Corollary D.2, the reconstruction formula and the
count bridge of Section 3.2, and the rewriting of the reconstruction in the proof of Lemma E.5)

> Write $\widehat A^{\mathrm{c}}$ for its degree-preserving, zero-diagonal correction:
> $\widehat A^{\mathrm{c}}_{ii}=0$, $\widehat A^{\mathrm{c}}_{ij}=\widehat A_{ij}
> +\frac{D_i-\sum_{j'\ne i}\widehat A_{ij'}}{n-1}$, $j\ne i$.
> Then $\sum_j\widehat A^{\mathrm{c}}_{ij}=D_i$ exactly.
> [...] For the same labels $\widehat z$, the single count definition
> $b_{i\ell}(A,\widehat z)=\sum_{j\ne i:\widehat z_j=\ell}A_{ij}$ gives
> $b_{i\ell}(\widehat A^{\mathrm{c}},\widehat z)-b_{i\ell}(\widehat A,\widehat z)
> =\frac{n_\ell(\widehat z)-\mathbf 1\{\widehat z_i=\ell\}}{n-1}
> \left(D_i-\sum_{j\ne i}\widehat A_{ij}\right)$,
> $\sum_{\ell=1}^K b_{i\ell}(\widehat A^{\mathrm{c}},\widehat z)=D_i$.
>
> Corollary D.2 (Exact-degree reconstruction and simple hollowing). Let $\widehat A^{\mathrm{c}}$
> be the exact-degree hollow reconstruction in [the formula above]. Then $\widehat A^{\mathrm{c}}\mathbf 1=A\mathbf 1$
> and $\mathrm{diag}(\widehat A^{\mathrm{c}})=0$ exactly. [...]
> Proof. The definition gives the exact row identity
> $(\widehat A^{\mathrm{c}} w)_i=[\widehat A(w-\bar w_{-i}\mathbf 1)]_i+D_i\bar w_{-i}
> -\widehat A_{ii}(w_i-\bar w_{-i})$, where $\bar w_{-i}=(n-1)^{-1}\sum_{j\ne i}w_j$.
>
> (Proof of Lemma E.5) write $v=A\mathbf 1-\widehat A\mathbf 1$ and
> $R_1=\widehat A+v\mathbf 1^\top/n$. With $r_i=(R_1)_{ii}$, the reconstruction formula is
> equivalently $\widehat A^{\mathrm{c}}=R_1+\frac{r\mathbf 1^\top}{n-1}-\frac n{n-1}\mathrm{diag}(r)$.

What is stated: the exact (non-asymptotic) algebraic part of the paper's degree correction.
For every n ≥ 2, every real n × n matrix Â (the spectral reconstruction, which the paper allows
to be signed and asymmetric), every degree vector D and every labelling z into K blocks, the
corrected matrix Â^c (i) has zero diagonal, (ii) has row sums D_i, (iii) satisfies the count
bridge for the block counts b_{iℓ}, (iv) has block counts summing over ℓ to D_i, (v) satisfies
the exact row identity from the proof of Corollary D.2 for every vector w, and (vi) equals
R_1 + r 1ᵀ/(n−1) − n/(n−1) diag(r) with v = D − Â1. The asymptotic O(1) statement of
Corollary D.2 and the probabilistic bounds of Lemma E.5 are not stated here.

Conventions: vertices are `Fin n`, blocks are `Fin K`; matrices are `Matrix (Fin n) (Fin n) ℝ`
and `M.mulVec w` is the matrix-vector product. In the paper D_i is the raw degree (D = A1 for the
observed adjacency A); here D is an arbitrary real vector, which contains that case.
`corr Ahat D` is Â^c, `blockCount A z i l` is b_{iℓ}(A, z), the set {j : z j = l} has cardinality
n_ℓ(z), and the sum over j ≠ i is the sum over `Finset.univ.erase i`.
-/

namespace OMA.S_arxiv_2610_40531

/-- The degree-preserving, zero-diagonal correction `Â^c` of a matrix `Â` with target row sums `D`. -/
noncomputable def corr {n : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else
    Ahat i j + (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1)

/-- The block counts `b_{iℓ}(A, z) = ∑_{j ≠ i, z_j = ℓ} A_{ij}`. -/
noncomputable def blockCount {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Fin K)
    (i : Fin n) (l : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ z j = l), A i j

theorem main : ∀ (n K : ℕ), 2 ≤ n → ∀ (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (z : Fin n → Fin K),
    (∀ i, corr Ahat D i i = 0) ∧
    (∀ i, ∑ j, corr Ahat D i j = D i) ∧
    (∀ i l, blockCount (corr Ahat D) z i l - blockCount Ahat z i l =
      (((Finset.univ.filter (fun j => z j = l)).card : ℝ) - (if z i = l then 1 else 0)) /
        ((n : ℝ) - 1) * (D i - ∑ j ∈ Finset.univ.erase i, Ahat i j)) ∧
    (∀ i, ∑ l, blockCount (corr Ahat D) z i l = D i) ∧
    (∀ (w : Fin n → ℝ) (i : Fin n),
      (corr Ahat D).mulVec w i =
        Ahat.mulVec (fun j => w j - (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1)) i
        + D i * ((∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1))
        - Ahat i i * (w i - (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1))) ∧
    (∀ i j, corr Ahat D i j =
      (Ahat i j + (D i - Ahat.mulVec (fun _ => 1) i) / n)
      + (Ahat i i + (D i - Ahat.mulVec (fun _ => 1) i) / n) / ((n : ℝ) - 1)
      - (n : ℝ) / ((n : ℝ) - 1) * (if i = j then Ahat i i + (D i - Ahat.mulVec (fun _ => 1) i) / n
          else 0)) := by
  sorry

end OMA.S_arxiv_2610_40531
