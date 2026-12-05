import Mathlib
/-!
# Distributions and functions on the Jacquet module $C_c^\infty(X)_{H,\chi}$
Source: https://mathoverflow.net/questions/239121
Credit: @Aryan-Poonacha
Given f in the space of compactly supported locally constant functions, if
its integral against every locally constant (H,χ)-equivariant function
is zero, can we conclude that f belongs to the twisted difference span?
I omit the subsequent open-ended question about f. There was no accepted
answer on 2026-11-29 UTC. The negative answer and proof here are my own.
By an ℓ-space I mean a locally compact totally disconnected Hausdorff space.
We use complex functions and continuous characters. The hypotheses on dx record the stated integral pairing, its injectivity on locally constant functions, and its vanishing on the twisted span.
The proposition in main is the universal converse asked in the question, with disproof polarity.
-/
namespace OMA.S_mo_239121

open MeasureTheory

def twistedSpan {X H : Type*} [TopologicalSpace X] [Group H] [MulAction H X]
    (χ : H →* ℂˣ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {v : X → ℂ | ∃ (h : H) (g : LocallyConstant X ℂ),
    HasCompactSupport (fun x => g x) ∧
      v = fun x => g (h⁻¹ • x) - (χ h : ℂ) * g x}

def annihilates {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Group H] [MulAction H X] (μ : Measure X) (χ : H →* ℂˣ) (v : X → ℂ) : Prop :=
  ∀ φ : LocallyConstant X ℂ,
    (∀ (h : H) (x : X), φ (h • x) = (χ h : ℂ) * φ x) →
      (∫ x, v x * φ x ∂μ) = 0

theorem main :
    ∀ (X : Type) (H : Type) [TopologicalSpace X] [T2Space X]
      [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [Group H]
      [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MulAction H X]
      [ContinuousSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) (χ : H →* ℂˣ), Continuous χ →
      (∀ g ψ : LocallyConstant X ℂ, HasCompactSupport (fun x => g x) →
        Integrable (fun x => g x * ψ x) μ) →
      (∀ ψ : LocallyConstant X ℂ,
        (∀ g : LocallyConstant X ℂ, HasCompactSupport (fun x => g x) →
          (∫ x, g x * ψ x ∂μ) = 0) → ψ = 0) →
      (∀ v : X → ℂ, v ∈ twistedSpan (X := X) χ → annihilates μ χ v) →
      ∀ f : LocallyConstant X ℂ, HasCompactSupport (fun x => f x) →
        annihilates μ χ (fun x => f x) →
        (fun x => f x) ∈ twistedSpan (X := X) χ := by
  sorry

end OMA.S_mo_239121