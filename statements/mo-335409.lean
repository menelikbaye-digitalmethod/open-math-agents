import Mathlib

namespace OMA.S_mo_335409

/-!
MathOverflow 335409, "Self-dual differential on 4-manifold with boundary"
(https://mathoverflow.net/questions/335409).

"Let $(M,g)$ be an oriented compact Riemannian $4$-manifold with boundary $\partial M$.
Let $a\in \Omega^1$ such that $*a|_{\partial M}=0$, i.e. $a(\nu)=0$ on $\partial M$, where $\nu$
denotes the unit normal field. Question. If $d^+a=0$, can we get $da=0$?"

`main` is the positive answer, for the closed unit ball `M = B̄⁴ ⊆ ℝ⁴` with the Euclidean metric and
the standard orientation `dx⁰ ∧ dx¹ ∧ dx² ∧ dx³` (one such manifold; Mathlib has no Hodge theory on
general manifolds with boundary). A smooth 1-form is a smooth map `a : ℝ⁴ → (ℝ⁴ →L[ℝ] ℝ)`; the outer
unit normal at a boundary point `x` is `x` itself, so `a(ν) = 0` reads `a x x = 0` for `‖x‖ = 1`.
`da(u, v) = Da(x)(u)(v) - Da(x)(v)(u)`, with components `ω i j = da(eᵢ, eⱼ)`. Since
`⋆(dx⁰∧dx¹) = dx²∧dx³`, `⋆(dx⁰∧dx²) = dx³∧dx¹`, `⋆(dx⁰∧dx³) = dx¹∧dx²`, the self-dual part
`d⁺a = (da + ⋆da)/2` vanishes iff `ω 0 1 + ω 2 3 = ω 0 2 + ω 3 1 = ω 0 3 + ω 1 2 = 0`.
-/

open EuclideanSpace in
theorem main :
    ∀ a : EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) a →
      (∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ = 1 → a x x = 0) →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        let ω : Fin 4 → Fin 4 → ℝ := fun i j =>
          fderiv ℝ a x (single i 1) (single j 1) - fderiv ℝ a x (single j 1) (single i 1)
        ω 0 1 + ω 2 3 = 0 ∧ ω 0 2 + ω 3 1 = 0 ∧ ω 0 3 + ω 1 2 = 0) →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ∀ u v : EuclideanSpace ℝ (Fin 4), fderiv ℝ a x u v - fderiv ℝ a x v u = 0 := by
  sorry

end OMA.S_mo_335409
