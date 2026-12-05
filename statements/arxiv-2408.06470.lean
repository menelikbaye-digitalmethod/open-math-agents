import Mathlib

/-!
# Error estimate for discrete variational inequalities

Ed Bueler, *Surface elevation errors in finite element Stokes models for glacier evolution*,
Theorem 12, equations (49) and (50).
https://arxiv.org/abs/2408.06470

The error between the continuous and discrete solutions is bounded by a continuous residual
and the infimum of a sum of approximation and consistency terms over the discrete set.
The continuous and discrete admissible sets may be nonnested. The coefficient of the
norm approximation term is the explicit one from the theorem.
-/

namespace OMA.S_arxiv_2408_06470

open NormedSpace

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Function.Surjective (inclusionInDoubleDual ℝ X) →
    ∀ (Xh : Submodule ℝ X) [FiniteDimensional ℝ Xh] (K Kh S : Set X),
    IsClosed K → Convex ℝ K → IsClosed Kh → Convex ℝ Kh →
    Kh ⊆ (Xh : Set X) → K ⊆ S →
    ∀ (f fh : X → StrongDual ℝ X) (ell : StrongDual ℝ X)
      (u uh : X) (q alpha : ℝ) (L : ℝ → ℝ),
    u ∈ K → uh ∈ Kh → uh ∈ S → 1 < q → 0 < alpha →
    (∀ v ∈ K, ell (v - u) ≤ f u (v - u)) →
    (∀ vh ∈ Kh, ell (vh - uh) ≤ fh uh (vh - uh)) →
    (∀ x ∈ S, ∀ y ∈ S, alpha * ‖x - y‖ ^ q ≤ (f x - f y) (x - y)) →
    (∀ R : ℝ, 0 ≤ R → 0 < L R) →
    (∀ R : ℝ, ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖f x - f y‖ ≤ L R * ‖x - y‖) →
    let q' := q / (q - 1)
    let Rh := max ‖u‖ ‖uh‖
    let C := (1 / q') * (2 / (q * alpha)) ^ (1 / (q - 1)) * L Rh ^ q'
    alpha / 2 * ‖u - uh‖ ^ q ≤ (f u - ell) (u - uh) +
      sInf ((fun vh : X => (f u - ell) (vh - u) +
        (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh) := by
  sorry

end OMA.S_arxiv_2408_06470
