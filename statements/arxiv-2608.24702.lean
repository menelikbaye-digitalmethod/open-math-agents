import Mathlib

/-!
# Hilbert–Schmidt norm of the next Fréchet derivative

Zhouzhe Wang, *On the equivalence of Sobolev norms in infinite
dimensions*, version 1, Lemma 3.1.
https://arxiv.org/abs/2608.24702

The Hilbert–Schmidt norm of the (k + 1)-st derivative equals the square
root of the sum of squared Hilbert–Schmidt norms of the coordinate
derivatives of the k-th derivative. Each norm uses the standard
orthonormal basis of the finite-dimensional Euclidean domain.
-/

namespace OMA.S_arxiv_2608_24702

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def hilbertSchmidtSq {n k : ℕ} (A : E n [×k]→L[ℝ] ℝ) : ℝ :=
  ∑ j : Fin k → Fin n, A (fun a => PiLp.single 2 (j a) 1) ^ 2

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (f : E n → ℝ), ContDiff ℝ (k + 1 : ℕ) f →
    ∀ x : E n,
      Real.sqrt (hilbertSchmidtSq (iteratedFDeriv ℝ (k + 1) f x)) =
        Real.sqrt (∑ i : Fin n,
          hilbertSchmidtSq (fderiv ℝ (iteratedFDeriv ℝ k f) x (PiLp.single 2 i 1))) := by
  sorry

end OMA.S_arxiv_2608_24702
