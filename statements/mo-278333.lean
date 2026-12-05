import Mathlib

/-!
# Interchanging direct sum and direct integral of Hilbert spaces

Source: https://mathoverflow.net/questions/278333

Given a `σ`-finite measure space `(Ω, μ)` and a countable family `(H^i_ω)_{ω ∈ Ω}` (`i : ℕ`)
of measurable fields of separable complex Hilbert spaces, the direct integral of the countable
Hilbert direct sum is canonically unitarily isomorphic to the countable Hilbert direct sum of the
direct integrals:
`∫^⊕_Ω (⨁_i H^i_ω) dμ(ω) ≃ₗᵢ[ℂ] ⨁_i (∫^⊕_Ω H^i_ω dμ(ω))`.

Following Hall (Quantum Theory for Mathematicians, p. 146), a measurable field of separable
Hilbert spaces over `(Ω, μ)` is represented via a measurable orthonormal frame by a measurable
dimension function `δ : Ω → ℕ∞`, identifying each fiber `H_ω` isometrically with
`{v : ℓ²(ℕ, ℂ) | ∀ k, δ ω ≤ k → v k = 0}`, and the direct integral with the closed Hilbert
subspace `directIntegralSubmodule μ δ ≤ Lp ℓ² 2 μ` of a.e. strongly measurable square-integrable
sections supported on `k < δ ω`. We formalize both:
1. the general interchange isomorphism `Lp (lp H 2) 2 μ ≃ₗᵢ[ℂ] lp (fun i => Lp (H i) 2 μ) 2`
   for any countable family `H : ℕ → Type` of complex Hilbert spaces, and
2. its restriction to Hall's variable-dimension measurable Hilbert fields `d : ℕ → Ω → ℕ∞`.
-/

namespace OMA.S_mo_278333

open MeasureTheory

/-- Separable model Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- Direct integral `∫^⊕_Ω H_ω dμ(ω)` of a measurable field of separable complex Hilbert spaces
with measurable dimension function `δ : Ω → ℕ∞`, realized inside `Lp SeqL2 2 μ` as the closed
subspace of square-integrable sections `s` satisfying `s ω k = 0` for `δ ω ≤ k` a.e. -/
noncomputable def directIntegralSubmodule {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (δ : Ω → ℕ∞) : Submodule ℂ (Lp SeqL2 2 μ) where
  carrier := {s : Lp SeqL2 2 μ | ∀ᵐ ω ∂μ, ∀ k : ℕ, (δ ω : ℕ∞) ≤ k → (s ω) k = 0}
  zero_mem' := by
    show ∀ᵐ ω ∂μ, ∀ k : ℕ, (δ ω : ℕ∞) ≤ k → (0 : Lp SeqL2 2 μ) ω k = 0
    filter_upwards [Lp.coeFn_zero SeqL2 2 μ] with ω hω k _
    simp only [hω, Pi.zero_apply, lp.coeFn_zero]
  add_mem' {s t} hs ht := by
    show ∀ᵐ ω ∂μ, ∀ k : ℕ, (δ ω : ℕ∞) ≤ k → (s + t) ω k = 0
    filter_upwards [Lp.coeFn_add s t, hs, ht] with ω hω hsω htω k hk
    simp only [hω, Pi.add_apply, lp.coeFn_add, hsω k hk, htω k hk, add_zero]
  smul_mem' c {s} hs := by
    show ∀ᵐ ω ∂μ, ∀ k : ℕ, (δ ω : ℕ∞) ≤ k → (c • s) ω k = 0
    filter_upwards [Lp.coeFn_smul c s, hs] with ω hω hsω k hk
    simp only [hω, Pi.smul_apply, lp.coeFn_smul, hsω k hk, smul_zero]

/-- Direct integral `∫^⊕_Ω (⨁_i H^i_ω) dμ(ω)` of the countable fiberwise Hilbert direct sum of a
family of measurable fields of separable Hilbert spaces with measurable dimensions `d : ℕ → Ω → ℕ∞`,
realized inside `Lp (lp (fun _ : ℕ => SeqL2) 2) 2 μ`. -/
noncomputable def sumDirectIntegralSubmodule {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) : Submodule ℂ (Lp (lp (fun _ : ℕ => SeqL2) 2) 2 μ) where
  carrier := {s : Lp (lp (fun _ : ℕ => SeqL2) 2) 2 μ |
    ∀ᵐ ω ∂μ, ∀ i k : ℕ, (d i ω : ℕ∞) ≤ k → ((s ω) i) k = 0}
  zero_mem' := by
    show ∀ᵐ ω ∂μ, ∀ i k : ℕ, (d i ω : ℕ∞) ≤ k →
      ((0 : Lp (lp (fun _ : ℕ => SeqL2) 2) 2 μ) ω i) k = 0
    filter_upwards [Lp.coeFn_zero (lp (fun _ : ℕ => SeqL2) 2) 2 μ] with ω hω i k _
    simp only [hω, Pi.zero_apply, lp.coeFn_zero]
  add_mem' {s t} hs ht := by
    show ∀ᵐ ω ∂μ, ∀ i k : ℕ, (d i ω : ℕ∞) ≤ k → ((s + t) ω i) k = 0
    filter_upwards [Lp.coeFn_add s t, hs, ht] with ω hω hsω htω i k hk
    simp only [hω, Pi.add_apply, lp.coeFn_add, hsω i k hk, htω i k hk, add_zero]
  smul_mem' c {s} hs := by
    show ∀ᵐ ω ∂μ, ∀ i k : ℕ, (d i ω : ℕ∞) ≤ k → ((c • s) ω i) k = 0
    filter_upwards [Lp.coeFn_smul c s, hs] with ω hω hsω i k hk
    simp only [hω, Pi.smul_apply, lp.coeFn_smul, hsω i k hk, smul_zero]

/-- Over a `σ`-finite measure space `(Ω, μ)`, direct integrals and countable Hilbert direct sums
commute via the canonical coordinate-evaluation unitary equivalence `(Φ s i) ω = (s ω) i` a.e.,
both for any countable family of complex Hilbert spaces `H` and for variable-dimension measurable
fields of separable Hilbert spaces `d : ℕ → Ω → ℕ∞`. -/
theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (H : ℕ → Type) [∀ i : ℕ, NormedAddCommGroup (H i)]
      [∀ i : ℕ, InnerProductSpace ℂ (H i)] [∀ i : ℕ, CompleteSpace (H i)],
      ∃ Φ : Lp (lp H 2) 2 μ ≃ₗᵢ[ℂ] lp (fun i : ℕ => Lp (H i) 2 μ) 2,
        ∀ (s : Lp (lp H 2) 2 μ) (i : ℕ), ∀ᵐ ω ∂μ, (Φ s i) ω = (s ω) i) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (d : ℕ → Ω → ℕ∞), (∀ i : ℕ, Measurable (d i)) →
      CompleteSpace (sumDirectIntegralSubmodule μ d) ∧
      (∀ i : ℕ, CompleteSpace (directIntegralSubmodule μ (d i))) ∧
      ∃ Ψ : sumDirectIntegralSubmodule μ d ≃ₗᵢ[ℂ]
          lp (fun i : ℕ => directIntegralSubmodule μ (d i)) 2,
        ∀ (s : sumDirectIntegralSubmodule μ d) (i : ℕ), ∀ᵐ ω ∂μ,
          (((Ψ s i : directIntegralSubmodule μ (d i)) : Lp SeqL2 2 μ) ω) =
            ((s : Lp (lp (fun _ : ℕ => SeqL2) 2) 2 μ) ω) i) := by
  sorry

end OMA.S_mo_278333
