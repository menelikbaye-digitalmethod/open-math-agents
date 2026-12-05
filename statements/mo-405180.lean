import Mathlib

/-!
# Holomorphic retraction implies holomorphic tubular neighbourhood?

Source: https://mathoverflow.net/questions/405180
-- Credit: @max-otc

Claim (the question's implicit conjecture, refuted by the counterexample in the answer): let `M` be a
complex manifold and `S ⊂ M` a compact complex submanifold admitting a holomorphic retraction
`r : M → S` (holomorphic, identity on `S`). Then there is a holomorphic tubular neighbourhood of `S`
in `M`: a biholomorphism from a neighbourhood of the zero section of the normal bundle of `S` onto a
neighbourhood of `S` in `M`, restricting to the identity on `S`.

Conventions:
* `M` is a Hausdorff, second countable complex manifold modelled on `ℂ^n`. "Holomorphic" means
  `MDifferentiable` with respect to the complex model `𝓘(ℂ, ℂ^n)`.
* The compact complex submanifold `S ⊂ M` is encoded as a compact complex manifold `S` modelled on `ℂ^m`
  together with an injective holomorphic immersion `ι : S → M`. Since `S` is compact and `M` is
  Hausdorff, this is the same as a compact complex submanifold.
* `r : M → S` is holomorphic with `r (ι x) = x`.
* A holomorphic tubular neighbourhood is a holomorphic vector bundle `N` over `S` (of some rank `k`),
  an open neighbourhood `U` of its zero section, and a biholomorphism `Φ` from `U` onto an open subset
  of `M` with `Φ (0_x) = ι x`. Such a bundle is automatically isomorphic to the normal bundle
  `TM|_S / TS`, because the vertical differential of `Φ` along the zero section induces the isomorphism.
  The biholomorphism is expressed through `Φ`, a holomorphic inverse `Ψ` on the image, and the image
  being open.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_405180

theorem main :
    ∀ (n m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
      [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
      (S : Type) [TopologicalSpace S] [CompactSpace S]
      [ChartedSpace (EuclideanSpace ℂ (Fin m)) S]
      [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω S]
      (ι : S → M) (r : M → S),
      MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ι →
      Function.Injective ι →
      (∀ x : S, Function.Injective
        (mfderiv 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ι x)) →
      MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) r →
      (∀ x : S, r (ι x) = x) →
      ∃ (k : ℕ) (N : S → Type) (_ : ∀ x, AddCommGroup (N x)) (_ : ∀ x, Module ℂ (N x))
        (_ : ∀ x, TopologicalSpace (N x))
        (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℂ (Fin k)) N))
        (_ : FiberBundle (EuclideanSpace ℂ (Fin k)) N)
        (_ : VectorBundle ℂ (EuclideanSpace ℂ (Fin k)) N)
        (_ : ContMDiffVectorBundle ω (EuclideanSpace ℂ (Fin k)) N
          𝓘(ℂ, EuclideanSpace ℂ (Fin m))),
        ∃ (U : Set (Bundle.TotalSpace (EuclideanSpace ℂ (Fin k)) N))
          (Φ : Bundle.TotalSpace (EuclideanSpace ℂ (Fin k)) N → M)
          (Ψ : M → Bundle.TotalSpace (EuclideanSpace ℂ (Fin k)) N),
          IsOpen U ∧
          (∀ x : S, (⟨x, 0⟩ : Bundle.TotalSpace (EuclideanSpace ℂ (Fin k)) N) ∈ U) ∧
          (∀ x : S, Φ ⟨x, 0⟩ = ι x) ∧
          MDifferentiableOn
            ((𝓘(ℂ, EuclideanSpace ℂ (Fin m))).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k)))
            𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Φ U ∧
          IsOpen (Φ '' U) ∧
          MDifferentiableOn 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
            ((𝓘(ℂ, EuclideanSpace ℂ (Fin m))).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin k)))
            Ψ (Φ '' U) ∧
          Set.LeftInvOn Ψ Φ U ∧
          Set.RightInvOn Ψ Φ (Φ '' U) := by
  sorry

end OMA.S_mo_405180
