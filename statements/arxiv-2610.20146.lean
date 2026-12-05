import Mathlib

/-!
# The gluing isomorphism of the two charts of the S₃ wonderful model

Source: https://arxiv.org/abs/2610.20146 (Matthew McMillan, *Gaudin from Cherednik*, Section 4
(The sheaf Gau(S₃) on X), subsection S₃-invariant charts on X, Lemma (lem:gluing-alg-iso))

> Set ζ = e^{2πi/3} throughout. [...] Define θ_μ = 1 + μ₂(ζ − 1) and θ_ν = 1 + ν₂(ζ² − 1).
> [...] Lemma. There is an isomorphism of algebras
> k[ν₁, ν₂, θ_ν⁻¹, (1 + ν₂(ζ − 1))⁻¹, (3ν₂ − 1)⁻¹, (3ν₂ − 2)⁻¹]
>   ≅ k[μ₁, μ₂, θ_μ⁻¹, (1 + μ₂(ζ² − 1))⁻¹, ((2ζ + 1)μ₂ − 1)⁻¹, ((ζ + 2)μ₂ − 2)⁻¹]
> given by ν₁ ↦ ζ²μ₁θ_μ, ν₂ ↦ ζμ₂θ_μ⁻¹, θ_μ ↦ θ_ν⁻¹.
> The inverse is given by μ₁ ↦ ζν₁θ_ν, μ₂ ↦ ζ²ν₂θ_ν⁻¹.

What is stated: the lemma, for every commutative ℂ-algebra k (this covers k = ℂ, and also the
coefficient ring 𝐤 = ℂ[c] used elsewhere in the paper). Both algebras are the localizations of the
polynomial ring k[x₀, x₁] (x₀ = ν₁, x₁ = ν₂ on the left, x₀ = μ₁, x₁ = μ₂ on the right) at the
product of the four listed elements (inverting a product is the same as inverting each factor).
There is a k-algebra isomorphism φ with φ(ν₁) = ζ²μ₁θ_μ and φ(ν₂) = ζμ₂θ_μ⁻¹, whose inverse
satisfies φ⁻¹(μ₁) = ζν₁θ_ν and φ⁻¹(μ₂) = ζ²ν₂θ_ν⁻¹; the clause “θ_μ ↦ θ_ν⁻¹” is stated as
φ⁻¹(θ_μ) = θ_ν⁻¹, together with the equivalent φ(θ_ν) = θ_μ⁻¹. Since θ_μ, θ_ν are units of the
respective localizations, an equation y = x·θ⁻¹ is written as y·θ = x.

Conventions: ζ = `Complex.exp (2 * π * I / 3)`, viewed in k via `algebraMap ℂ k`; polynomials are
`MvPolynomial (Fin 2) k` with `X 0`, `X 1` the two variables; the localizations are
`Localization.Away f`.
-/

namespace OMA.S_arxiv_2610_20146

open MvPolynomial

/-- ζ = e^{2πi/3}. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- ζ in the coefficient algebra k. -/
noncomputable def z (k : Type) [CommRing k] [Algebra ℂ k] : k := algebraMap ℂ k ζ

/-- θ_ν = 1 + ν₂(ζ² − 1), with ν₂ = X 1. -/
noncomputable def thetaNu (k : Type) [CommRing k] [Algebra ℂ k] : MvPolynomial (Fin 2) k :=
  1 + X 1 * C (z k ^ 2 - 1)

/-- θ_μ = 1 + μ₂(ζ − 1), with μ₂ = X 1. -/
noncomputable def thetaMu (k : Type) [CommRing k] [Algebra ℂ k] : MvPolynomial (Fin 2) k :=
  1 + X 1 * C (z k - 1)

/-- The product of the elements inverted in the ν-chart:
θ_ν (1 + ν₂(ζ − 1)) (3ν₂ − 1) (3ν₂ − 2). -/
noncomputable def fNu (k : Type) [CommRing k] [Algebra ℂ k] : MvPolynomial (Fin 2) k :=
  thetaNu k * (1 + X 1 * C (z k - 1)) * (C 3 * X 1 - 1) * (C 3 * X 1 - 2)

/-- The product of the elements inverted in the μ-chart:
θ_μ (1 + μ₂(ζ² − 1)) ((2ζ + 1)μ₂ − 1) ((ζ + 2)μ₂ − 2). -/
noncomputable def fMu (k : Type) [CommRing k] [Algebra ℂ k] : MvPolynomial (Fin 2) k :=
  thetaMu k * (1 + X 1 * C (z k ^ 2 - 1)) * (C (2 * z k + 1) * X 1 - 1) *
    (C (z k + 2) * X 1 - 2)

/-- The ν-chart algebra k[ν₁, ν₂, θ_ν⁻¹, (1 + ν₂(ζ − 1))⁻¹, (3ν₂ − 1)⁻¹, (3ν₂ − 2)⁻¹]. -/
abbrev Anu (k : Type) [CommRing k] [Algebra ℂ k] := Localization.Away (fNu k)

/-- The μ-chart algebra k[μ₁, μ₂, θ_μ⁻¹, (1 + μ₂(ζ² − 1))⁻¹, ((2ζ + 1)μ₂ − 1)⁻¹, ((ζ + 2)μ₂ − 2)⁻¹]. -/
abbrev Amu (k : Type) [CommRing k] [Algebra ℂ k] := Localization.Away (fMu k)

/-- The image of a polynomial in the ν-chart algebra. -/
noncomputable abbrev inNu (k : Type) [CommRing k] [Algebra ℂ k] (p : MvPolynomial (Fin 2) k) :
    Anu k :=
  algebraMap (MvPolynomial (Fin 2) k) (Anu k) p

/-- The image of a polynomial in the μ-chart algebra. -/
noncomputable abbrev inMu (k : Type) [CommRing k] [Algebra ℂ k] (p : MvPolynomial (Fin 2) k) :
    Amu k :=
  algebraMap (MvPolynomial (Fin 2) k) (Amu k) p

theorem main : ∀ (k : Type) [CommRing k] [Algebra ℂ k],
    ∃ φ : Anu k ≃ₐ[k] Amu k,
      φ (inNu k (X 0)) = inMu k (C (z k ^ 2) * X 0 * thetaMu k) ∧
      φ (inNu k (X 1)) * inMu k (thetaMu k) = inMu k (C (z k) * X 1) ∧
      φ (inNu k (thetaNu k)) * inMu k (thetaMu k) = 1 ∧
      φ.symm (inMu k (X 0)) = inNu k (C (z k) * X 0 * thetaNu k) ∧
      φ.symm (inMu k (X 1)) * inNu k (thetaNu k) = inNu k (C (z k ^ 2) * X 1) ∧
      φ.symm (inMu k (thetaMu k)) * inNu k (thetaNu k) = 1 := by
  sorry

end OMA.S_arxiv_2610_20146
