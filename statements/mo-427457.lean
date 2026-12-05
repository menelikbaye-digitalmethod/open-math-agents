import Mathlib

/-!
# From time-dependent Hamiltonians to time-dependent Poisson structures

Source: https://mathoverflow.net/questions/427457
-- Credit: @max-otc

Question (Bedovlat): Let `(M, {.,.})` be a smooth Poisson manifold and
`H ∈ C^∞(M × ℝ, ℝ)`. Does there exist `H₀ ∈ C^∞(M, ℝ)` and a smooth
parameter-dependent Poisson bracket `{.,.}_t` on `M` such that
`{H(., t), f} = {H₀, f}_t` for all `t ∈ ℝ` and all `f ∈ C^∞(M, ℝ)`?

The claim stated here is the affirmative answer (the asker's expectation that this
"seems doable"), in full generality.

Conventions: `M` is a smooth (`C^∞`), Hausdorff, second countable manifold modelled on
`EuclideanSpace ℝ (Fin n)`. A Poisson bracket is an `ℝ`-bilinear, antisymmetric map on
`C^∞(M, ℝ)` satisfying the Leibniz rule in the second slot and the Jacobi identity.
A parameter-dependent bracket `B t` is smooth when `(x, t) ↦ B t f g x` is smooth on
`M × ℝ` for all smooth `f, g`.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_427457

/-- The algebra `C^∞(M, ℝ)` of smooth real functions on `M`. -/
abbrev SmoothFun (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type :=
  ContMDiffMap (𝓡 n) 𝓘(ℝ) M ℝ ∞

/-- `B` is a Poisson bracket on `C^∞(M, ℝ)`. -/
structure IsPoissonBracket (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (B : SmoothFun n M →ₗ[ℝ] SmoothFun n M →ₗ[ℝ] SmoothFun n M) : Prop where
  antisymm : ∀ f g, B f g = - B g f
  leibniz : ∀ f g h, B f (g * h) = B f g * h + g * B f h
  jacobi : ∀ f g h, B f (B g h) = B (B f g) h + B g (B f h)

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (B₀ : SmoothFun n M →ₗ[ℝ] SmoothFun n M →ₗ[ℝ] SmoothFun n M),
      IsPoissonBracket n M B₀ →
      ∀ H : M × ℝ → ℝ, ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ H →
        ∃ (H₀ : SmoothFun n M)
          (B : ℝ → SmoothFun n M →ₗ[ℝ] SmoothFun n M →ₗ[ℝ] SmoothFun n M),
          (∀ t, IsPoissonBracket n M (B t)) ∧
          (∀ f g : SmoothFun n M,
            ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => B p.2 f g p.1)) ∧
          (∀ (t : ℝ) (Ht : SmoothFun n M), (∀ x, Ht x = H (x, t)) →
            ∀ f : SmoothFun n M, B₀ Ht f = B t H₀ f) := by
  sorry

end OMA.S_mo_427457
