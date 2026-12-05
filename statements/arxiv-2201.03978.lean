import Mathlib

/-!
# Discrete energy stability for the variable penalty method

Kiera Kean, Xihui Xie, and Shuxian Xu,
*A Doubly Adaptive Penalty Method for the Navier Stokes Equations*, Theorem 10.
https://arxiv.org/abs/2201.03978

The velocity inclusion, gradient, and divergence map the test space to their real
L² spaces. The skew convection form vanishes on the diagonal. The weak step is
equation (19), and the dual forcing norm is the least bound against the gradient norm.
The two conclusions are the full energy identity and stability inequality.
-/

open scoped RealInnerProductSpace

namespace OMA.S_arxiv_2201_03978

theorem main :
    ∀ {X H G D : Type*} [AddCommGroup X] [Module ℝ X]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      [NormedAddCommGroup D] [InnerProductSpace ℝ D]
      (velocity : X →ₗ[ℝ] H) (gradient : X →ₗ[ℝ] G) (divergence : X →ₗ[ℝ] D)
      (u : ℕ → X) (transport : ℕ → LinearMap.BilinForm ℝ X)
      (force : ℕ → X →ₗ[ℝ] ℝ) (dualNorm : ℕ → ℝ)
      (k ν : ℝ) (hk : 0 < k) (hν : 0 < ν) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
      (M : ℕ) (hskew : ∀ n v, transport n v v = 0)
      (hdual : ∀ n, IsLeast {C : ℝ | 0 ≤ C ∧ ∀ v, |force n v| ≤ C * ‖gradient v‖}
        (dualNorm n))
      (hstep : ∀ n < M, ∀ v,
        ⟪velocity (u (n + 1)) - velocity (u n), velocity v⟫ / k +
          transport n (u (n + 1)) v +
          ν * ⟪gradient (u (n + 1)), gradient v⟫ +
          ⟪divergence (u (n + 1)), divergence v⟫ / ε (n + 1) = force (n + 1) v),
      (‖velocity (u M)‖ ^ 2 / 2 +
        (∑ n ∈ Finset.range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2))) =
        ‖velocity (u 0)‖ ^ 2 / 2 +
          (∑ n ∈ Finset.range M, k * force (n + 1) (u (n + 1))) ∧
      (‖velocity (u M)‖ ^ 2 / 2 +
        (∑ n ∈ Finset.range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2))) ≤
        ‖velocity (u 0)‖ ^ 2 / 2 +
          (∑ n ∈ Finset.range M, k / (2 * ν) * dualNorm (n + 1) ^ 2) := by
  sorry

end OMA.S_arxiv_2201_03978
