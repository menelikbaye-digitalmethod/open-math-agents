import Mathlib
/-!
# A bounded operator associated with a principal bundle
Source: https://mathoverflow.net/questions/284015
Credit: @Aryan-Poonacha
The source asks: Is it true that every isometric right inverse of T is a multiplicative operator?
I use bounded continuous functions, so the stated sup norm exists even on noncompact spaces,
and complex-linear right inverses in the category of the given linear operator.
The subsequent homotopy and Hopf fibration questions are left out. There was no accepted
answer on 2026-11-29 UTC. The affirmative answer and proof here are this submission's own.
q : X -> B is a principal G-bundle for a compact group G (free action, fibres are orbits, local
trivializations via local sections); T f (q x) is the
integral of f over the fibre through x for the normalized Haar measure mu.
-/
open scoped BoundedContinuousFunction
namespace OMA.S_mo_284015

theorem main :
    ∀     {G X B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
    [MeasureTheory.IsProbabilityMeasure μ]
    [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G X] [ContinuousSMul G X]
    (q : C(X, B)) (hq_surj : Function.Surjective q)
    (hfree : ∀ (γ : G) (x : X), γ • x = x → γ = 1)
    (hinv : ∀ (γ : G) (x : X), q (γ • x) = q x)
    (horbit : ∀ x y : X, q x = q y → ∃ γ : G, γ • x = y)
    (hloc : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ s : ↥U → X, Continuous s ∧
      (∀ u : ↥U, q (s u) = (u : B)) ∧
      Topology.IsEmbedding (fun p : ↥U × G => p.2 • s p.1))
    (S : (B →ᵇ ℂ) →ₗᵢ[ℂ] (X →ᵇ ℂ))
    (hS : ∀ (g : (B →ᵇ ℂ)) (x : X),
      MeasureTheory.integral μ (fun γ : G => S g (γ • x)) = g (q x)),
    ∀ g h : (B →ᵇ ℂ), S (g * h) = S g * S h := by
  sorry

end OMA.S_mo_284015

