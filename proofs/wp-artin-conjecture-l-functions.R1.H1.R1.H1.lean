import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `wp-artin-conjecture-l-functions.R1.H1.R1.H1`

Extracts the scalar character `χ g = ρ g (fun _ => 1) 0` of a faithful 1-dimensional Galois
representation `ρ` on `Fin 1 → ℂ`. At unramified primes the inertia group is trivial so
`inertiaProjection ρ q = 1` and `LinearMap.det` evaluates to `1 - Np^(-s) * χ σ`; at ramified
primes faithfulness forces `χ` to be nontrivial on inertia, so character orthogonality gives
`inertiaProjection ρ q = 0` and `localFactor ρ p q σ s = 1`.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1.H1 := by
  intro K M _ _ _ _ _ _ _ ρ hinj
  have hscalar : ∀ L : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ),
      L = (L (fun _ => 1) 0) • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) := by
    intro L
    apply LinearMap.ext
    intro v
    funext i
    have hv : v = v 0 • (fun _ : Fin 1 => (1 : ℂ)) := by
      ext j
      fin_cases j
      simp
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    conv_lhs => rw [hv]
    simp [map_smul, mul_comm]
  let χ : (M ≃ₐ[K] M) →* ℂ :=
    { toFun := fun g => ρ g (fun _ => 1) 0
      map_one' := by simp
      map_mul' := fun g h => by
        have h1 : ρ g = (ρ g (fun _ => 1) 0) • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
          hscalar (ρ g)
        have h2 : ρ h = (ρ h (fun _ => 1) 0) • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
          hscalar (ρ h)
        have hmul : ρ (g * h) = (ρ g (fun _ => 1) 0 * ρ h (fun _ => 1) 0) •
            (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) := by
          apply LinearMap.ext
          intro v
          conv_lhs => rw [map_mul, Module.End.mul_apply, h1, h2]
          simp only [LinearMap.smul_apply, Module.End.one_apply, mul_smul]
        simpa using congrArg (fun L : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) => L (fun _ => 1) 0) hmul }
  have hρ : ∀ g : M ≃ₐ[K] M, ρ g = χ g • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
    fun g => hscalar (ρ g)
  have hχinj : Function.Injective χ := by
    intro g h hgh
    apply hinj
    rw [hρ g, hρ h, hgh]
  have hchar_zero : ∀ {G : Type} [Group G] [Fintype G] (φ : G →* ℂ) (a : G),
      φ a ≠ 1 → (∑ g : G, φ g) = 0 := by
    intro G _ _ φ a ha
    have hshift : φ a * (∑ g : G, φ g) = ∑ g : G, φ g := by
      rw [Finset.mul_sum]
      have hstep : (∑ g : G, φ a * φ g) = ∑ g : G, φ (a * g) :=
        Finset.sum_congr rfl fun g _ => (map_mul φ a g).symm
      rw [hstep]
      exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
    have hne : φ a - 1 ≠ 0 := sub_ne_zero.mpr ha
    apply mul_left_cancel₀ hne
    rw [mul_zero, sub_mul, one_mul, hshift, sub_self]
  refine ⟨χ, hχinj, fun p q σ s => ⟨?_, ?_⟩⟩
  · intro hunram
    have hpi : OMA.S_wp_artin_conjecture_l_functions.inertiaProjection ρ q = 1 := by
      rw [OMA.R_wp_artin_conjecture_l_functions_R1.projection_subgroup ρ q]
      have hall1 : ∀ g : q.inertia (M ≃ₐ[K] M), g = 1 := fun g =>
        Subtype.ext
          (hunram g.1 ((OMA.R_wp_artin_conjecture_l_functions_R1.inertia_iff_mem g.1 q).mpr g.2))
      have hcard1 : Nat.card (q.inertia (M ≃ₐ[K] M)) = 1 :=
        Nat.card_eq_one_iff_exists.mpr ⟨1, hall1⟩
      rw [hcard1, Finset.sum_eq_single (1 : q.inertia (M ≃ₐ[K] M))]
      · simp
      · intro g _ hg
        exact absurd (hall1 g) hg
      · intro hnot
        simp at hnot
    unfold OMA.S_wp_artin_conjecture_l_functions.localFactor
    rw [hpi]
    have hcomp : ρ σ ∘ₗ (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) =
        χ σ • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) := by
      rw [hρ σ]
      apply LinearMap.ext
      intro v
      simp
    rw [hcomp, smul_smul]
    have hsub : (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) -
        ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ) • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) =
        (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ) • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) := by
      apply LinearMap.ext
      intro v
      simp [sub_smul]
    rw [hsub, LinearMap.det_smul]
    have hrank : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
    have hdet1 : LinearMap.det (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) = 1 := LinearMap.det_id
    rw [hrank, pow_one, hdet1, mul_one]
  · rintro ⟨τ, hτin, hτne⟩
    have hpi : OMA.S_wp_artin_conjecture_l_functions.inertiaProjection ρ q = 0 := by
      rw [OMA.R_wp_artin_conjecture_l_functions_R1.projection_subgroup ρ q]
      let τ₀ : q.inertia (M ≃ₐ[K] M) :=
        ⟨τ, (OMA.R_wp_artin_conjecture_l_functions_R1.inertia_iff_mem τ q).mp hτin⟩
      let φ : q.inertia (M ≃ₐ[K] M) →* ℂ := χ.comp (q.inertia (M ≃ₐ[K] M)).subtype
      have hne : φ τ₀ ≠ 1 := fun h0 => hτne (hχinj (h0.trans (map_one χ).symm))
      have hsum : (∑ g : q.inertia (M ≃ₐ[K] M), ρ g) =
          (∑ g : q.inertia (M ≃ₐ[K] M), φ g) • (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun g _ => hρ g.1
      rw [hsum, hchar_zero φ τ₀ hne, zero_smul, smul_zero]
    unfold OMA.S_wp_artin_conjecture_l_functions.localFactor
    rw [hpi, LinearMap.comp_zero, smul_zero, sub_zero]
    have hdet1 : LinearMap.det (1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) = 1 := LinearMap.det_id
    rw [hdet1, inv_one]
