import Mathlib

/-!
# Kernel matrices of polynomial kernels: Vandermonde factorization and invertibility

Source: https://arxiv.org/abs/2212.07658, Lemma 4 and Proposition 6 (Giacomo Elefante,
Wolfgang Erb, Francesco Marchetti, Emma Perracchione, Davide Poggiali and Gabriele Santin,
"Interpolation with the polynomial kernels")

For a ≥ 0 and a natural number p the polynomial kernel on ℝ^d is k(x, y) = (a + ⟨x, y⟩)^p.
Let I be the set of multi-indices ζ in ℕ^d with |ζ| ≤ p if a > 0, and with |ζ| = p if a = 0, and
let d_ζ = p! a^(p - |ζ|) / ((p - |ζ|)! ζ!) (which is p! / ζ! when a = 0). For points
x_1, ..., x_N in ℝ^d let A = (k(x_i, x_j)) be the kernel matrix and let V = (x_i^ζ) be the
N × |I| monomial Vandermonde matrix. Then

* (Lemma 4) A = V D Vᵀ, where D is the diagonal matrix with entries d_ζ;
* (Proposition 6, first equivalence) A is invertible if and only if V has full row rank N.

Modelling notes. A point of ℝ^d is a function `Fin d → ℝ` and a multi-index is a function
`Fin d → ℕ`; the columns of V are indexed by the finite set I itself, so no enumeration of I is
chosen. With the convention 0^0 = 1 the single formula for d_ζ covers both cases a > 0 and a = 0.
The paper states Lemma 4 for a > 0; here it is stated for all a ≥ 0, which is what Proposition 6
uses for a = 0. Proposition 6 additionally assumes N ≤ |I| and pairwise distinct points; both
are consequences of either side of the equivalence and are not needed, so they are omitted.
The second equivalence of Proposition 6 (X_N extends to a polynomially unisolvent set) is not
part of this statement.
-/

namespace OMA.S_arxiv_2212_07658

open scoped Classical in
/-- The index set I_a(p, d): multi-indices ζ with |ζ| ≤ p, and moreover |ζ| = p when a = 0. -/
noncomputable def idx (d p : ℕ) (a : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (p + 1)).filter
    fun ζ => ∑ i, ζ i ≤ p ∧ (a = 0 → ∑ i, ζ i = p)

/-- The weight d_ζ = p! a^(p - |ζ|) / ((p - |ζ|)! ζ!). -/
noncomputable def weight {d : ℕ} (p : ℕ) (a : ℝ) (ζ : Fin d → ℕ) : ℝ :=
  (p.factorial : ℝ) * a ^ (p - ∑ i, ζ i) /
    (((p - ∑ i, ζ i).factorial : ℝ) * ∏ i, ((ζ i).factorial : ℝ))

/-- The kernel matrix A = ((a + ⟨x_i, x_j⟩)^p) of the points x_1, ..., x_N. -/
noncomputable def kernelMatrix {d N : ℕ} (p : ℕ) (a : ℝ) (x : Fin N → Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (a + ∑ k, x i k * x j k) ^ p

/-- The monomial Vandermonde matrix V = (x_i^ζ), with columns indexed by I_a(p, d). -/
noncomputable def vandermonde {d N : ℕ} (p : ℕ) (a : ℝ) (x : Fin N → Fin d → ℝ) :
    Matrix (Fin N) (idx d p a) ℝ :=
  fun i ζ => ∏ k, x i k ^ ζ.1 k

theorem main : ∀ (d p N : ℕ) (a : ℝ) (x : Fin N → Fin d → ℝ), 0 ≤ a →
    kernelMatrix p a x =
        vandermonde p a x * Matrix.diagonal (fun ζ : idx d p a => weight p a ζ.1) *
          (vandermonde p a x).transpose ∧
      ((kernelMatrix p a x).det ≠ 0 ↔ (vandermonde p a x).rank = N) := by
  sorry

end OMA.S_arxiv_2212_07658
