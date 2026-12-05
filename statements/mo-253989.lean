import Mathlib

/-!
# MathOverflow 253989: Inverse and implicit function theorems with domain

Source: https://mathoverflow.net/questions/253989
Credit: @YevhenDiachenko0

`X` is a Banach space over `𝕜` (real or complex), `A` a closed linear operator of `X` with domain
`D = A.domain` (a `LinearPMap`, not assumed bounded; density of `D` is NOT assumed, the post says
dense if needed), `U` an open set, `b : U → X` analytic, and `Φ x = A x + b x` on `U ∩ D`.
Hypothesis at `x₀ ∈ U ∩ D`: the operator `A + Db(x₀) : D → X` is injective and has a bounded right
inverse `S : X → X` (with values in `D`). Claim asked: there are an open neighbourhood `V` of
`Φ x₀` and an analytic `Ψ` on `V` with values in `D ∩ U` such that `Φ (Ψ z) = z` for all `z ∈ V`.
`Db(x₀)` is the Frechet derivative `fderiv 𝕜 b x₀`; analytic means `AnalyticOnNhd`.
-/

namespace OMA.S_mo_253989

open Topology

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (A : X →ₗ.[𝕜] X) (U : Set X) (b : X → X) (x₀ : A.domain),
      A.IsClosed → IsOpen U → AnalyticOnNhd 𝕜 b U → (x₀ : X) ∈ U →
      Function.Injective (fun x : A.domain => A x + fderiv 𝕜 b (x₀ : X) (x : X)) →
      (∃ S : X →L[𝕜] X, ∀ y : X, ∃ h : S y ∈ A.domain,
        A ⟨S y, h⟩ + fderiv 𝕜 b (x₀ : X) (S y) = y) →
      ∃ (V : Set X) (Ψ : X → X), IsOpen V ∧ A x₀ + b (x₀ : X) ∈ V ∧ AnalyticOnNhd 𝕜 Ψ V ∧
        ∀ z ∈ V, ∃ h : Ψ z ∈ A.domain, Ψ z ∈ U ∧ A ⟨Ψ z, h⟩ + b (Ψ z) = z := by
  sorry

end OMA.S_mo_253989
