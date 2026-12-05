import OMAReductions.R_wp_artin_conjecture_l_functions_R1

-- Reduction wp-artin-conjecture-l-functions.R1.H1.R1 of step wp-artin-conjecture-l-functions.R1.H1

/-!
# Scalar Character Evaluation for Faithful 1-Dimensional Artin L-Functions

Reduces `wp-artin-conjecture-l-functions.R1.H1` (Artin's conjecture for faithful 1-dimensional
representations `ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 1 → ℂ)` of abelian Galois extensions
`M / K`) to scalar Euler products of primitive Galois characters `χ : (M ≃ₐ[K] M) →* ℂ`:

* `H1`: every faithful 1-dimensional representation `ρ` is scalar multiplication by an injective
  character `χ : (M ≃ₐ[K] M) →* ℂ`; by character orthogonality on the inertia subgroup `I_q`, the
  Euler factor `localFactor ρ p q σ s` equals `(1 - Np^(-s) * χ σ)⁻¹` at unramified primes and
  collapses to `1` at ramified primes.
* `H2`: Hecke's theorem in pure scalar form — for any finite abelian Galois extension `M / K` and
  injective nontrivial character `χ : (M ≃ₐ[K] M) →* ℂ`, the scalar Euler product with factors
  `(1 - Np^(-s) * χ σ)⁻¹` at unramified primes and `1` at ramified primes extends to an entire
  function.
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

/-- Scalar evaluation of Euler factors for faithful 1-dimensional Galois representations:
`ρ` induces an injective character `χ : Gal(M/K) →* ℂ` whose Euler factor is
`(1 - Np^(-s) * χ σ)⁻¹` at unramified primes and `1` at ramified primes. -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 1 → ℂ)),
    Function.Injective ρ →
    ∃ χ : (M ≃ₐ[K] M) →* ℂ, Function.Injective χ ∧
      ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M) (s : ℂ),
        ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
          localFactor ρ p q σ s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
        ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) →
          localFactor ρ p q σ s = 1)

/-- Hecke's theorem for primitive 1-dimensional Galois characters: the scalar Euler product of a
faithful nontrivial character `χ : Gal(M/K) →* ℂ` extends to an entire function. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (χ : (M ≃ₐ[K] M) →* ℂ),
    Function.Injective χ → (∀ g h : M ≃ₐ[K] M, g * h = h * g) → (∃ g, χ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s : ℂ,
          ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
            f p s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
          ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) →
            f p s = 1)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1.H1 := by
  intro heval hhecke K M _ _ _ _ _ _ _ ρ hinj hab hnt f hf
  obtain ⟨χ, hχinj, hloc⟩ := heval K M ρ hinj
  have hχnt : ∃ g, χ g ≠ 1 := by
    obtain ⟨g, hg⟩ := hnt
    refine ⟨g, fun h1 => hg ?_⟩
    have hge1 : g = 1 := hχinj (h1.trans (map_one χ).symm)
    rw [hge1, map_one]
  refine hhecke K M χ hχinj hab hχnt f ?_
  intro p q σ hq hqp hσ s
  have hfp := hf p q σ hq hqp hσ s
  obtain ⟨hunram, hram⟩ := hloc p q σ s
  exact ⟨fun hu => hfp.trans (hunram hu), fun hr => hfp.trans (hram hr)⟩

end OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1
