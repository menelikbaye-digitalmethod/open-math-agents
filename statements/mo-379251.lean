import Mathlib

/-!
# MathOverflow 379251: Dominant singularity of a multivariate complex function and Cauchy integral formula

Source: https://mathoverflow.net/questions/379251
Credit: @YevhenDiachenko0

The post takes `f : ℂ^d → ℂ`, a polydisc `D_ρ = {z : |z_i| < ρ_i}` containing no singularity of `f`,
the expansion `f(z) = ∑_{i ∈ ℕ^d} f_i z^i`, and states the bound
`|a_i| ≤ (2π)^d ρ^{-k} sup_{z ∈ D} |f(z)|`. Q1 asks: is that statement correct? (Q2 is an
open-ended request about how to choose the polydisc.) `main` is the statement of Q1.

Conventions: the post writes `a_i` for the Taylor coefficient `f_i` and `ρ^{-k}` for `ρ^{-i}`
(neither `a` nor `k` is introduced there), and this is the reading formalized: `c i` is the
coefficient of `z^i = ∏ k, z k ^ i k` and `ρ^{-i} = (∏ k, ρ k ^ i k)⁻¹`. Multi-indices are
functions `Fin d → ℕ`; `no singularity in the polydisc` is `DifferentiableOn ℂ f` on the open
polydisc; the expansion is an unconditional sum (`HasSum`) at every point of the open polydisc;
`sup_{z ∈ D} |f(z)|` is replaced by an arbitrary upper bound `M` of `|f|` on the open polydisc
(equivalent when the supremum is finite; when it is infinite the bound is void).
-/

namespace OMA.S_mo_379251

theorem main : ∀ (d : ℕ) (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ) (c : (Fin d → ℕ) → ℂ) (M : ℝ),
    (∀ k, 0 < ρ k) →
    DifferentiableOn ℂ f {z | ∀ k, ‖z k‖ < ρ k} →
    (∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z)) →
    (∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M) →
    ∀ i : Fin d → ℕ, ‖c i‖ ≤ (2 * Real.pi) ^ d * (∏ k, ρ k ^ i k)⁻¹ * M := by
  sorry

end OMA.S_mo_379251
