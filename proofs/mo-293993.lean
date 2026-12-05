import OMAStatements.S_mo_293993
import Mathlib

open scoped TensorProduct Pointwise nonZeroDivisors

namespace OMA.S_mo_293993

private theorem length_comp_range {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hg : Function.Injective g) :
    Module.length R (C ⧸ LinearMap.range (g.comp f)) =
      Module.length R (B ⧸ LinearMap.range f) + Module.length R (C ⧸ LinearMap.range g) := by
  let U := LinearMap.range (g.comp f)
  have hU : U ≤ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  have hcomap : U.comap g = LinearMap.range f := by
    simp only [U, LinearMap.range_comp, Submodule.comap_map_eq_of_injective hg]
  let u := (LinearMap.range f).mapQ U g hcomap.ge
  have hu : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    simp [u, Submodule.ker_mapQ, hcomap]
  have hexact : Function.Exact u (Submodule.factor hU) := by
    rw [LinearMap.exact_iff, Submodule.ker_mapQ, Submodule.range_mapQ]
    simp
  exact Module.length_eq_add_of_exact u _ hu (Submodule.factor_surjective hU) hexact

private theorem length_torsion_ne_top {R M : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hdim : ringKrullDim R = 1) (ht : Module.IsTorsion R M) :
    Module.length R M ≠ ⊤ := by
  obtain ⟨a, ha, ha'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  let I : Ideal R := Ideal.span {a}
  let S := R ⧸ I
  have hdim' : ringKrullDim S ≤ 0 := by
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa [hdim, S, I] using ringKrullDim_quotient_succ_le_of_nonZeroDivisor ha'
  let : Ring.KrullDimLE 0 S := Ring.krullDimLE_iff.mpr (by simpa using hdim')
  let : IsArtinianRing S := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  have hTa : Module.IsTorsionBy R M a :=
    fun m => Submodule.mem_annihilator.mp ha m Submodule.mem_top
  have hTI : Module.IsTorsionBySet R M I :=
    (Module.isTorsionBySet_span_singleton_iff a).mpr hTa
  let : Module S M := hTI.module
  let : IsScalarTower R S M := hTI.isScalarTower
  let : Module.Finite S M := Module.Finite.of_restrictScalars_finite R S M
  rw [Module.length_eq_of_surjective (R := S) (S := R) (M := M)
    (Ideal.Quotient.mk_surjective (I := I))]
  exact Module.length_ne_top

private theorem length_free_mod {R F : Type*} [CommRing R] [AddCommGroup F]
    [Module R F] {r : ℕ} (b : Module.Basis (Fin r) R F) (a : R) :
    Module.length R (QuotSMulTop a F) =
      (r : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
  let S := R ⧸ Ideal.span ({a} : Set R)
  let e : QuotSMulTop a F ≃ₗ[R] (Fin r → S) :=
    (QuotSMulTop.equivQuotTensor a F).trans ((b.baseChange S).equivFun.restrictScalars R)
  rw [e.length_eq, Module.length_pi]
  simp [S]

private theorem smul_top_eq_range {R X : Type*} [CommRing R] [AddCommGroup X]
    [Module R X] (a : R) :
    (a • (⊤ : Submodule R X)) = (DistribSMul.toLinearMap R X a).range := by
  rw [Submodule.pointwise_smul_def, Submodule.map_top]

private theorem finite_length_mod {R M : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] [Module.Finite R M]
    (hdim : ringKrullDim R = 1) (a : R) (ha : a ≠ 0) :
    Module.length R (QuotSMulTop a M) =
      (Module.finrank R M : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
  let r := Module.finrank R M
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := M) (n := r) le_rfl
  let F := Submodule.span R (Set.range v)
  let b : Module.Basis (Fin r) R F := Module.Basis.span hv
  have hF : Module.finrank R F = r := by
    simpa using Module.finrank_eq_card_basis b
  have hQ : Module.finrank R (M ⧸ F) = 0 := by
    have h := F.finrank_quotient_add_finrank
    omega
  have hT : Module.IsTorsion R (M ⧸ F) := Module.finrank_eq_zero_iff_isTorsion.mp hQ
  have hlen := length_torsion_ne_top hdim hT
  let aM := DistribSMul.toLinearMap R M a
  let aF := DistribSMul.toLinearMap R F a
  have hcomm : aM.comp F.subtype = F.subtype.comp aF := by
    ext x
    rfl
  have hm := length_comp_range F.subtype aM (smul_right_injective M ha)
  have hf := length_comp_range aF F.subtype Subtype.val_injective
  have hFlen : Module.length R (M ⧸ F.subtype.range) = Module.length R (M ⧸ F) :=
    (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype F)).length_eq
  have e : Module.length R (M ⧸ LinearMap.range aM) + Module.length R (M ⧸ F) =
      Module.length R (F ⧸ LinearMap.range aF) + Module.length R (M ⧸ F) := by
    rw [hFlen, hcomm] at hm
    rw [hFlen] at hf
    exact (add_comm _ _).trans (hm.symm.trans hf)
  have eqLength := ENat.add_left_injective_of_ne_top hlen e
  calc
    Module.length R (QuotSMulTop a M) = Module.length R (M ⧸ aM.range) :=
      (Submodule.quotEquivOfEq _ _ (smul_top_eq_range (X := M) a)).length_eq
    _ = Module.length R (F ⧸ aF.range) := eqLength
    _ = Module.length R (QuotSMulTop a F) :=
      (Submodule.quotEquivOfEq _ _ (smul_top_eq_range (X := ↥F) a)).symm.length_eq
    _ = _ := length_free_mod b a

end OMA.S_mo_293993

open OMA.S_mo_293993

theorem OMA.solution : type_of% @OMA.S_mo_293993.main := by
  intro R M _ _ _ _ _ _ _ hdim a ha
  classical
  let Q := QuotSMulTop a M
  change Module.length R Q ≤ _
  rw [Module.length_eq_coheight]
  apply Order.coheight_le_iff.mpr
  intro p _
  let q : M →ₗ[R] Q := Submodule.mkQ _
  have hwitness (i : Fin p.length) : ∃ w : M, q w ∈ p i.succ ∧ q w ∉ p i.castSucc := by
    obtain ⟨x, hx, hx'⟩ := SetLike.exists_of_lt (show p i.castSucc < p i.succ from p.step i)
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (a • (⊤ : Submodule R M)) x
    exact ⟨w, hx, hx'⟩
  choose w hw hw' using hwitness
  let G := Submodule.span R (Set.range w)
  let : Module.Finite R G := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range w))
  let lift (i : Fin p.length) : G := ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  let f : QuotSMulTop a G →ₗ[R] Q := QuotSMulTop.map a G.subtype
  have hf (i : Fin p.length) : f (Submodule.Quotient.mk (lift i)) = q (w i) := by
    dsimp only [f]
    rw [QuotSMulTop.map_apply_mk]
    rfl
  let s : LTSeries (Submodule R (QuotSMulTop a G)) :=
    { length := p.length
      toFun := fun i => (p i).comap f
      step := fun i => by
        apply lt_of_le_of_ne (Submodule.comap_mono (show p i.castSucc < p i.succ from p.step i).le)
        intro hEq
        have hi : Submodule.Quotient.mk (lift i) ∈ (p i.succ).comap f := by
          change f (Submodule.Quotient.mk (lift i)) ∈ p i.succ
          rw [hf]
          exact hw i
        apply hw' i
        rw [← hEq] at hi
        change f (Submodule.Quotient.mk (lift i)) ∈ p i.castSucc at hi
        rwa [hf] at hi }
  have hchain : (p.length : ℕ∞) ≤ Module.length R (QuotSMulTop a G) := by
    rw [Module.length_eq_coheight]
    exact Order.coheight_le_iff.mp le_rfl (p := s) bot_le
  refine hchain.trans ?_
  rw [finite_length_mod hdim a ha]
  have hrank : Module.finrank R G ≤ Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) := by
    let K := FractionRing R
    have bc := TensorProduct.isBaseChange R M K
    have hlt : Module.rank K (K ⊗[R] M) < Cardinal.aleph0 := Module.rank_lt_aleph0 _ _
    have hRlt : Module.rank R M < Cardinal.aleph0 := by
      have e := bc.lift_rank_eq
      apply Cardinal.lift_lt.mp
      rw [Cardinal.lift_aleph0, ← e]
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.mpr hlt
    rw [bc.finrank_eq]
    exact Cardinal.toNat_le_toNat G.rank_le hRlt
  gcongr
