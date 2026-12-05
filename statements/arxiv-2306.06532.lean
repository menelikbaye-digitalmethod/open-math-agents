import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2306_06532

/-- The Kuramoto vector field on a finite network with coupling matrix `K` and
constant natural frequency `ω`. -/
noncomputable def kuramotoField {ι : Type} [Fintype ι]
    (K : Matrix ι ι ℝ) (ω : ℝ) (θ : ι → ℝ) : ι → ℝ :=
  fun i => ω + ∑ j : ι, K i j * Real.sin (θ j - θ i)

/-- `θ` solves the Kuramoto ODE with coupling matrix `K` and natural frequency `ω`. -/
def SolvesKuramoto {ι : Type} [Fintype ι]
    (K : Matrix ι ι ℝ) (ω : ℝ) (θ : ℝ → ι → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun s : ℝ => θ s i) (kuramotoField K ω (θ t) i) t

/-- The multiplex Kuramoto vector field: `A` is the intra-layer coupling matrix,
`C` is the inter-layer coupling matrix, and `ψ (l,i)` is the phase of oscillator
`i` in layer `l`. -/
noncomputable def multiplexField {M N : Type} [Fintype M] [Fintype N]
    (A : Matrix N N ℝ) (C : Matrix M M ℝ) (ω : ℝ) (ψ : M × N → ℝ) : M × N → ℝ :=
  fun li =>
    ω + ∑ j : N, A li.2 j * Real.sin (ψ (li.1, j) - ψ li) +
      ∑ k : M, C li.1 k * Real.sin (ψ (k, li.2) - ψ li)

/-- `ψ` solves the multiplex Kuramoto ODE with intra-layer matrix `A`,
inter-layer matrix `C`, and natural frequency `ω`. -/
def SolvesMultiplex {M N : Type} [Fintype M] [Fintype N]
    (A : Matrix N N ℝ) (C : Matrix M M ℝ) (ω : ℝ) (ψ : ℝ → M × N → ℝ) : Prop :=
  ∀ t li, HasDerivAt (fun s : ℝ => ψ s li) (multiplexField A C ω (ψ t) li) t

/-- Composed solutions of synchronized patterns in multiplex Kuramoto networks:
if `θ` solves the intra-layer Kuramoto system and `φ` solves the inter-layer
Kuramoto system, then the phase `(l,i) ↦ θ i + φ l` solves the multiplex
Kuramoto system whose natural frequency is the sum of the two natural
frequencies. -/
theorem main :
    ∀ {M N : Type} [Fintype M] [Fintype N]
      (A : Matrix N N ℝ) (C : Matrix M M ℝ) (ωA ωC : ℝ)
      (θ : ℝ → N → ℝ) (φ : ℝ → M → ℝ),
      SolvesKuramoto A ωA θ →
      SolvesKuramoto C ωC φ →
      SolvesMultiplex A C (ωA + ωC) (fun t li => θ t li.2 + φ t li.1) := by
  sorry

end OMA.S_arxiv_2306_06532
