import Mathlib

namespace OMA.S_arxiv_2301_08459

/-!
# The Koiran-Skomra question about Hessians has a negative answer

arXiv:2301.08459 (E. Ballico, E. Ventura), On the Koiran-Skomra's question about Hessians.

Question 1.1 (Koiran-Skomra). Let n ≥ 2 and d ≥ 3. Let f ∈ ℂ[x_1, ..., x_n] be homogeneous
of degree d such that its Hessian determinant is H(f) = α (x_1 ⋯ x_n)^(d-2) for some α ≠ 0.
Does it follow that f = α_1 x_1^d + ⋯ + α_n x_n^d for some constants α_j ∈ ℂ?

The paper gives a negative answer (Theorem 2.1). We state that the implication asked about
fails: it is not true for all n ≥ 2, d ≥ 3 and all such f.
-/

open MvPolynomial

/-- The Hessian determinant `det (∂² f / ∂x_i ∂x_j)` of a polynomial in `n` variables. -/
noncomputable def hessianDet {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  (Matrix.of fun i j : Fin n => pderiv i (pderiv j f)).det

/-- The Koiran-Skomra question has a negative answer. -/
theorem main :
    ¬ ∀ (n d : ℕ), 2 ≤ n → 3 ≤ d →
      ∀ f : MvPolynomial (Fin n) ℂ, f.IsHomogeneous d →
        ∀ α : ℂ, α ≠ 0 → hessianDet f = C α * (∏ i, X i) ^ (d - 2) →
          ∃ c : Fin n → ℂ, f = ∑ i, C (c i) * X i ^ d := by
  sorry

end OMA.S_arxiv_2301_08459
