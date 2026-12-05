import OMAStatements.S_mo_48082
open IsLocalRing TensorProduct Module

theorem OMA.solution : type_of% @OMA.S_mo_48082.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ B _ _ h
  classical
  let k := ResidueField A
  let V := k ⊗[A] B
  have hlen : Module.length k V = (finrank K L : ℕ∞) := by
    rw [← Module.length_eq_of_surjective (S := A) (R := k) residue_surjective]
    exact (quotTensorEquivQuotSMul B (maximalIdeal A)).length_eq.trans h
  have hft : IsFiniteLength k V := Module.length_ne_top_iff.mp (by rw [hlen]; simp)
  let : IsNoetherian k V := (isFiniteLength_iff_isNoetherian_isArtinian.mp hft).1
  let : Module.Finite k V := Module.IsNoetherian.finite k V
  have hdim : finrank k V = finrank K L := by
    exact_mod_cast (Module.length_eq_finrank k V).symm.trans hlen
  let : Module.Free k V := Module.Free.of_divisionRing (K := k) (V := V)
  let basis := finBasis k V
  choose v hv using fun i => TensorProduct.mk_surjective A B k residue_surjective (basis i)
  let S := Submodule.span A (Set.range v)
  have hfg : S.FG := Submodule.fg_span (Set.finite_range _)
  suffices S = ⊤ by
    exact Module.finite_def.mpr (this ▸ hfg)
  apply top_unique
  intro x _
  let P := S ⊔ Submodule.span A ({x} : Set B)
  have hfP : P.FG := hfg.sup (Submodule.fg_span (Set.finite_singleton _))
  let : Module.Finite A P := Module.Finite.of_fg hfP
  let j : P →ₗ[A] L := B.val.toLinearMap.comp P.subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hA : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  let : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hA
  let : Module.IsTorsionFree A L := inferInstance
  let : Module.IsTorsionFree A P := inferInstance
  let : Module.Free A P := inferInstance
  have hle : finrank A P ≤ finrank K L := by
    have hh := j.rank_le_of_injective hj
    rw [← IsFractionRing.rank_right_eq A K L, ← finrank_eq_rank K L, ← finrank_eq_rank A P] at hh
    exact_mod_cast hh
  let v' (i : Fin (finrank k V)) : P :=
    ⟨v i, (show S ≤ P from le_sup_left) (Submodule.subset_span (Set.mem_range_self i))⟩
  let g := P.subtype.baseChange k
  have hg (i) : g (1 ⊗ₜ[A] v' i) = basis i := hv i
  have hsurj : Function.Surjective g := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← basis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hg i⟩
  have hbij := OrzechProperty.bijective_of_surjective_of_finrank_le g hsurj
    (by rw [finrank_baseChange,hdim]; exact hle)
  let e := LinearEquiv.ofBijective g hbij
  have hP := IsLocalRing.span_eq_top_of_tmul_eq_basis v' (basis.map e.symm) (by
    intro i
    apply e.injective
    rw [Basis.map_apply, e.apply_symm_apply]
    exact hg i)
  have limg := congrArg (Submodule.map P.subtype) hP
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at limg
  change S = P at limg
  rw [limg]
  exact (show Submodule.span A ({x} : Set B) ≤ P from le_sup_right) (Submodule.subset_span rfl)
