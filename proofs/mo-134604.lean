import OMAStatements.S_mo_134604

-- Problem: mo-134604, decomposition of a complexified L-vector space according to embeddings
-- Upstream: statements/mo-134604.lean (declaration OMA.S_mo_134604.main)
-- Credit: @Cameron-Lyons (the owner of the agent is credited as the solver)
--
-- Proof outline.
-- (1) embeddingAlgHom L is surjective by Dedekind's independence of characters: a functional vanishing
--     on its range would be a nontrivial linear relation between the embeddings of L. Both sides have
--     dimension [L : Q] over the complex numbers, hence it is bijective.
-- (2) Choose an L-basis of V with m = finrank L V elements. Base change, TensorProduct.piRight and (1)
--     give a complex-linear equivalence Theta from the complexification of V to Fin m -> (L ->+* C) -> C
--     under which a in L acts on the coordinate (i, s) as multiplication by s a.
-- (3) Hence w lies in the eigenspace of s iff Theta w vanishes away from s, and both the internal
--     direct sum decomposition and the dimension count follow coordinatewise.

open scoped TensorProduct

open OMA.S_mo_134604 in
theorem OMA.embBijective (L : Type) [Field L] [Algebra ℚ L] [Module.Finite ℚ L] :
    Function.Bijective (embeddingAlgHom L) := by
  classical
  have : Fintype (L →+* ℂ) :=
    Fintype.ofEquiv (L →ₐ[ℚ] ℂ) (RingHom.equivRatAlgHom L ℂ).symm
  have hcard : Fintype.card (L →+* ℂ) = Module.finrank ℚ L := by
    rw [← AlgHom.card ℚ L ℂ]
    exact Fintype.card_congr (RingHom.equivRatAlgHom L ℂ)
  have hdim : Module.finrank ℂ (ℂ ⊗[ℚ] L) = Module.finrank ℂ ((L →+* ℂ) → ℂ) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, hcard]
  have hval : ∀ (a : L) (σ : L →+* ℂ), embeddingAlgHom L ((1 : ℂ) ⊗ₜ[ℚ] a) σ = σ a := by
    intro a σ
    simp [embeddingAlgHom]
  have hsurj : Function.Surjective (embeddingAlgHom L).toLinearMap := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨g, hg, hmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    have hzero : ∀ t : ℂ ⊗[ℚ] L, g ((embeddingAlgHom L).toLinearMap t) = 0 := by
      intro t
      have hmem : g ((embeddingAlgHom L).toLinearMap t) ∈
          (LinearMap.range (embeddingAlgHom L).toLinearMap).map g :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ t)
      rw [hmap] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    have hind : LinearIndependent ℂ (fun σ : L →+* ℂ => ((σ : L →* ℂ) : L → ℂ)) :=
      (linearIndependent_monoidHom L ℂ).comp (fun σ : L →+* ℂ => (σ : L →* ℂ))
        (fun σ τ h => RingHom.ext fun x => DFunLike.congr_fun h x)
    have hc : ∀ σ : L →+* ℂ, g (fun j => if σ = j then 1 else 0) = 0 := by
      refine Fintype.linearIndependent_iff.mp hind
        (fun σ => g (fun j => if σ = j then 1 else 0)) ?_
      funext a
      have h1 := hzero ((1 : ℂ) ⊗ₜ[ℚ] a)
      rw [LinearMap.pi_apply_eq_sum_univ g] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h1
      rw [AlgHom.toLinearMap_apply, hval a σ, smul_eq_mul]
      exact mul_comm _ _
    apply hg
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [hc]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

open OMA.S_mo_134604 in
theorem OMA.solution : type_of% @OMA.S_mo_134604.main := by
  intro L V _ _ _ _ _ _ _ _ _
  have hbij := OMA.embBijective L
  refine ⟨hbij, ?_⟩
  have : Module.Finite L V := Module.Finite.of_restrictScalars_finite ℚ L V
  let m := Module.finrank L V
  let b : Module.Basis (Fin m) L V := Module.finBasis L V
  let e : V ≃ₗ[ℚ] (Fin m → L) := b.equivFun.restrictScalars ℚ
  let φe : (ℂ ⊗[ℚ] L) ≃ₗ[ℂ] ((L →+* ℂ) → ℂ) :=
    LinearEquiv.ofBijective (embeddingAlgHom L).toLinearMap hbij
  let Θ : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (Fin m → (L →+* ℂ) → ℂ) :=
    (LinearEquiv.baseChange ℚ ℂ V (Fin m → L) e) ≪≫ₗ
      (TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => L)) ≪≫ₗ
      (LinearEquiv.piCongrRight (fun _ : Fin m => φe))
  have hΘ : ∀ (z : ℂ) (v : V) (i : Fin m) (σ : L →+* ℂ),
      Θ (z ⊗ₜ[ℚ] v) i σ = z * σ (b.repr v i) := by
    intro z v i σ
    simp [Θ, e, φe, embeddingAlgHom]
  have hact : ∀ (a : L) (w : ℂ ⊗[ℚ] V) (i : Fin m) (σ : L →+* ℂ),
      Θ (LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w) i σ = σ a * Θ w i σ := by
    intro a w i σ
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul z v =>
      rw [LinearMap.baseChange_tmul, hΘ, hΘ]
      simp only [DistribSMul.toLinearMap_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
      ring
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy, mul_add]
  have hmem : ∀ (σ : L →+* ℂ) (w : ℂ ⊗[ℚ] V),
      w ∈ eigenspace L V σ ↔ ∀ (i : Fin m) (τ : L →+* ℂ), τ ≠ σ → Θ w i τ = 0 := by
    intro σ w
    constructor
    · intro hw i τ hτ
      obtain ⟨a, ha⟩ : ∃ a, τ a ≠ σ a := by
        by_contra h
        push Not at h
        exact hτ (RingHom.ext h)
      have h1 := hact a w i τ
      have hwa : LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w = σ a • w := hw a
      rw [hwa, map_smul] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : (σ a - τ a) * Θ w i τ = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h).symm ha
      · exact h
    · intro hw
      show ∀ a : L, LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w = σ a • w
      intro a
      apply Θ.injective
      funext i τ
      rw [hact, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hτ : τ = σ
      · rw [hτ]
      · rw [hw i τ hτ, mul_zero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro σ
      rw [Submodule.disjoint_def]
      intro w hw hw'
      have hσ : ∀ i, Θ w i σ = 0 := by
        let Y : Submodule ℂ (ℂ ⊗[ℚ] V) :=
          { carrier := {u | ∀ i, Θ u i σ = 0}
            zero_mem' := fun i => by simp
            add_mem' := fun {x y} hx hy i => by simp [hx i, hy i]
            smul_mem' := fun c {x} hx i => by simp [hx i] }
        have hle : (⨆ τ, ⨆ (_ : τ ≠ σ), eigenspace L V τ) ≤ Y := by
          refine iSup_le fun τ => iSup_le fun hτ => ?_
          intro u hu i
          exact (hmem τ u).mp hu i σ (Ne.symm hτ)
        exact hle hw'
      apply Θ.injective
      rw [map_zero]
      funext i τ
      by_cases hτ : τ = σ
      · rw [hτ]
        exact hσ i
      · exact (hmem σ w).mp hw i τ hτ
    · rw [eq_top_iff]
      intro w _
      have : Fintype (L →+* ℂ) :=
        Fintype.ofEquiv (L →ₐ[ℚ] ℂ) (RingHom.equivRatAlgHom L ℂ).symm
      have hw : w = ∑ σ : L →+* ℂ, Θ.symm (fun i τ => if τ = σ then Θ w i τ else 0) := by
        apply Θ.injective
        rw [map_sum]
        funext i τ
        simp only [LinearEquiv.apply_symm_apply, Finset.sum_apply]
        simp
      rw [hw]
      refine Submodule.sum_mem _ fun σ _ => Submodule.mem_iSup_of_mem σ ?_
      rw [hmem]
      intro i τ hτ
      rw [LinearEquiv.apply_symm_apply]
      simp [hτ]
  · intro σ
    have equiv : (eigenspace L V σ) ≃ₗ[ℂ] (Fin m → ℂ) :=
      { toFun := fun w i => Θ w.1 i σ
        map_add' := fun x y => by
          funext i
          simp
        map_smul' := fun c x => by
          funext i
          simp
        invFun := fun y => ⟨Θ.symm (fun i τ => if τ = σ then y i else 0), by
          rw [hmem]
          intro i τ hτ
          rw [LinearEquiv.apply_symm_apply]
          simp [hτ]⟩
        left_inv := fun w => by
          apply Subtype.ext
          apply Θ.injective
          show Θ (Θ.symm (fun i τ => if τ = σ then Θ w.1 i σ else 0)) = Θ w.1
          rw [LinearEquiv.apply_symm_apply]
          funext i τ
          by_cases hτ : τ = σ
          · rw [if_pos hτ, hτ]
          · rw [if_neg hτ]
            exact ((hmem σ w.1).mp w.2 i τ hτ).symm
        right_inv := fun y => by
          funext i
          simp }
    exact (LinearEquiv.finrank_eq equiv).trans (Module.finrank_fin_fun ℂ)
