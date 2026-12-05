import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Error estimates for projection onto the Wiener chaos expansion for stochastic Sobolev spaces (stochastic Rellich–Kondrachov theorem)

Source: https://mathoverflow.net/questions/466226

Use the Hermite coefficient realization of the Brownian $L^2(\Omega,\mathcal F_1;\mathbb R^n)$.
Choose a countably infinite orthonormal basis of $L^2([0,1];\mathbb R^n)$ from dyadic step
functions by orthonormalizing a nested sequence of dyadic step spaces. The Wiener integrals
of the basis elements are independent standard Gaussian coordinates and are finite linear
combinations of Brownian increments. They span the dyadic Brownian increments, which generate
$\mathcal F_1$ up to completion by path continuity.
The normalized Hermite products of these coordinates give an orthonormal basis indexed by
finitely supported natural multi-indices. The additional $\mathrm{Fin}(n)$ index records
the output coordinate. The total degree $k$ indexes the chaos with generator eigenvalue $-k$.

On polynomial random variables the Sobolev norm is the $\ell^2$ norm of the coefficients
multiplied in degree $k$ by $(1+k)^{s/2}$. Finite Hermite sums have dense weighted
coefficient image, so the Sobolev completion is modeled by the full $\ell^2$ of weighted
coefficients. For $s\geq 0$, undoing the weights realizes the embedding into ordinary $L^2$.
The first $N$ chaoses have degrees $0,\ldots,N-1$, including the constants.

For every $s\geq 0$ the image of the Sobolev unit ball fails to have compact closure.
The supremum of the $L^2$ truncation error over the unit ball is $(1+N)^{-s/2}$.
-/

namespace OMA.S_mo_466226

abbrev HermiteIndex (n : ℕ) := Fin n × (ℕ →₀ ℕ)

abbrev WienerL2 (n : ℕ) : Type := lp (fun _ : HermiteIndex n => ℝ) 2

/-- Total degree of the Hermite product. -/
def chaosDegree {n : ℕ} (i : HermiteIndex n) : ℕ :=
  i.2.sum fun _ k => k

/-- Inverse Sobolev weight on chaos of degree `k`. -/
noncomputable def inverseWeight (s : ℝ) (k : ℕ) : ℝ :=
  Real.rpow ((k : ℝ) + 1) (-s / 2)

/-- Map from the weighted Sobolev coordinates to the ordinary $L^2$ coordinates. -/
noncomputable def sobolevEmbedding {n : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (g : WienerL2 n) : WienerL2 n :=
  ⟨fun i => inverseWeight s (chaosDegree i) * g i,
    (lp.memℓp g).mono' (fun i => by
      have hbase : (1 : ℝ) ≤ (chaosDegree i : ℝ) + 1 :=
        le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hpow : inverseWeight s (chaosDegree i) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hbase
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by norm_num))
      have hnonneg : 0 ≤ inverseWeight s (chaosDegree i) :=
        Real.rpow_nonneg (by positivity) _
      change ‖inverseWeight s (chaosDegree i) * g i‖ ≤ ‖g i‖
      rw [norm_mul, Real.norm_of_nonneg hnonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) hpow)⟩

/-- The orthogonal projection which keeps exactly the Hermite coordinates of degree below `N`. -/
noncomputable def chaosProjection {n : ℕ} (N : ℕ) (f : WienerL2 n) : WienerL2 n :=
  ⟨fun i => if chaosDegree i < N then f i else 0,
    (lp.memℓp f).mono' (fun i => by split <;> simp)⟩

/-- Relative compactness and the sharp projection error for the stochastic Sobolev unit ball. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (s : ℝ) (hs : 0 ≤ s),
    ¬ IsCompact (closure (sobolevEmbedding s hs '' Metric.closedBall (0 : WienerL2 n) 1)) ∧
    ∀ (N : ℕ), 0 < N →
      sSup ((fun f => ‖chaosProjection N f - f‖) ''
        (sobolevEmbedding s hs '' Metric.closedBall (0 : WienerL2 n) 1)) = inverseWeight s N := by
  sorry

end OMA.S_mo_466226
