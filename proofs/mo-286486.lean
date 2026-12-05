import OMAStatements.S_mo_286486

/- Crux (Chen, Iyengar, and Marczinzik, Proposition 2.3 at degree zero).
For every left Artinian unital ring R, every finitely generated left R-module M,
and J the Jacobson radical of R, if Ext¹_R(M,J) is zero then M is projective.
The algebraic step is that if every R-linear map M → R/J lifts to R, then M
is a direct summand of a finite free module.
-/

open CategoryTheory CategoryTheory.Abelian
open scoped BigOperators

universe u v

namespace OMA.RadicalDimension

variable {R : Type u} [Ring R]

private theorem projective_of_lifts [IsArtinianRing R] {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (lift : ∀ f : M →ₗ[R] R ⧸ Ring.jacobson R,
      ∃ g : M →ₗ[R] R, (Ring.jacobson R).mkQ.comp g = f) :
    Module.Projective R M := by
  classical
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  let J : Ideal R := Ring.jacobson R
  let T : Submodule R M := Module.jacobson R M
  let B := Fin n → R ⧸ J
  let q : (Fin n → R) →ₗ[R] B :=
    LinearMap.pi fun i => J.mkQ.comp (LinearMap.proj i)
  have hq : Function.Surjective q := by
    intro x
    choose z hz using fun i => J.mkQ_surjective (x i)
    exact ⟨z, funext hz⟩
  have hker : q.ker ≤ (T.mkQ.comp p).ker := by
    intro x hx
    have hxj (i : Fin n) : x i ∈ J := by
      have hi := congrFun (LinearMap.mem_ker.mp hx) i
      exact (Submodule.Quotient.mk_eq_zero J).mp hi
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ]
    apply Finset.sum_eq_zero
    intro i _
    have hi := Module.le_comap_jacobson
      (LinearMap.toSpanSingleton R M (p fun j => if i = j then 1 else 0)) (hxj i)
    exact (Submodule.Quotient.mk_eq_zero T).mpr hi
  let p₀ : B →ₗ[R] M ⧸ T :=
    (q.ker.liftQ (T.mkQ.comp p) hker).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hp₀ : p₀.comp q = T.mkQ.comp p := by
    apply LinearMap.ext
    intro x
    change q.ker.liftQ _ hker ((q.quotKerEquivOfSurjective hq).symm (q x)) = _
    rw [← q.quotKerEquivOfSurjective_apply_mk hq x, LinearEquiv.symm_apply_apply]
    rfl
  have hp₀s : Function.Surjective p₀ := by
    intro z
    obtain ⟨x, hx⟩ := T.mkQ_surjective z
    obtain ⟨y, rfl⟩ := hp x
    exact ⟨q y, (LinearMap.congr_fun hp₀ y).trans hx⟩
  have hJ : IsSemisimpleModule R (R ⧸ J) :=
    (IsArtinian.isSemisimpleModule_iff_jacobson R (R ⧸ J)).mpr
      (Module.jacobson_quotient_jacobson R R)
  have hB : IsSemisimpleModule R B := by
    dsimp [B]
    infer_instance
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property p₀ hp₀s LinearMap.id
  choose g hg using fun i : Fin n => lift ((LinearMap.proj i).comp (s.comp T.mkQ))
  let f : M →ₗ[R] (Fin n → R) := LinearMap.pi g
  have hf (x : M) : q (f x) = s (T.mkQ x) :=
    funext fun i => LinearMap.congr_fun (hg i) x
  have htop (x : M) : T.mkQ (p (f x)) = T.mkQ x := by
    calc
      T.mkQ (p (f x)) = p₀ (q (f x)) := (LinearMap.congr_fun hp₀ (f x)).symm
      _ = p₀ (s (T.mkQ x)) := congrArg p₀ (hf x)
      _ = T.mkQ x := LinearMap.congr_fun hs _
  let e : M →ₗ[R] M := p.comp f
  have he : Function.Surjective e := by
    apply LinearMap.range_eq_top.mp
    rcases eq_top_or_exists_le_coatom e.range with h | ⟨m, hm, hle⟩
    · exact h
    exfalso
    apply hm.ne_top
    apply top_unique
    intro x _
    have hx : x - e x ∈ T := by
      apply (Submodule.Quotient.mk_eq_zero T).mp
      change T.mkQ (x - e x) = 0
      rw [map_sub, show T.mkQ (e x) = T.mkQ x from htop x, sub_self]
    have hTm : T ≤ m := sInf_le hm
    have hmem := m.add_mem (hTm hx) (hle (LinearMap.mem_range_self e x))
    simpa using hmem
  let E := LinearEquiv.ofBijective e ⟨IsNoetherian.injective_of_surjective_endomorphism e he, he⟩
  refine Module.Projective.of_split f (E.symm.toLinearMap.comp p) ?_
  ext x
  exact E.symm_apply_apply x

private abbrev radical (R : Type u) [Ring R] : ModuleCat.{max u v} R :=
  ModuleCat.of R (ULift.{v} ↥(Ring.jacobson R))

private noncomputable abbrev idealSequence (I : Ideal R) :
    ShortComplex (ModuleCat.{max u v} R) :=
  ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv : ULift.{v} I ≃ₗ[R] I)
    (ULift.moduleEquiv : ULift.{v} R ≃ₗ[R] R)
    (ULift.moduleEquiv : ULift.{v} (R ⧸ I) ≃ₗ[R] R ⧸ I)
    I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero

private theorem idealSequence_shortExact (I : Ideal R) :
    (idealSequence.{u,v} I).ShortExact :=
  ModuleCat.shortComplexOfConj_shortExact _ _ _ _ _ (LinearMap.exact_subtype_mkQ I)
    I.injective_subtype I.mkQ_surjective

private theorem projective_of_ext_radical [IsArtinianRing R]
    (M : ModuleCat.{max u v} R) [Module.Finite R M]
    (h : Subsingleton (Ext M (radical.{u,v} R) 1)) : Projective M := by
  let J := Ring.jacobson R
  let eR : ULift.{v} R ≃ₗ[R] R := ULift.moduleEquiv
  let eQ : ULift.{v} (R ⧸ J) ≃ₗ[R] R ⧸ J := ULift.moduleEquiv
  let S := idealSequence.{u,v} J
  have hS : S.ShortExact := idealSequence_shortExact J
  have hproj : Module.Projective R M := by
    apply projective_of_lifts
    intro f
    let F : M ⟶ S.X₃ := ModuleCat.ofHom (eQ.symm.toLinearMap.comp f)
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ M hS (Ext.mk₀ F)
      (rfl : 0 + 1 = 1) (by exact Subsingleton.elim _ _)
    let G := Ext.homEquiv₀ x
    have hG : G ≫ S.g = F := (Ext.mk₀_bijective _ _).1 (by
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
      exact hx)
    refine ⟨eR.toLinearMap.comp G.hom, LinearMap.ext fun m => ?_⟩
    exact congrArg eQ (congrArg (fun k : M ⟶ S.X₃ => k m) hG)
  exact (IsProjective.iff_projective (R := R) M).1 hproj

private theorem finite_projectiveDimensionLE_of_ext_radical [IsArtinianRing R]
    (n : ℕ) (M : ModuleCat.{max u v} R) [Module.Finite R M]
    (h : Subsingleton (Ext M (radical.{u,v} R) (n + 1))) :
    HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    exact (projective_iff_hasProjectiveDimensionLE_zero M).1
      (projective_of_ext_radical M h)
  | succ n ih =>
    obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' R M
    let e : ULift.{v} (Fin k → R) ≃ₗ[R] (Fin k → R) := ULift.moduleEquiv
    let p' := p.comp e.toLinearMap
    let S := p'.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer (hp.comp e.surjective)
    have hP : Projective S.X₂ :=
      (IsProjective.iff_projective (R := R) (ULift.{v} (Fin k → R))).1 inferInstance
    have hK : Module.Finite R S.X₁ := by
      change Module.Finite R ↥(LinearMap.ker p')
      infer_instance
    have hExt : Subsingleton (Ext S.X₁ (radical.{u,v} R) (n + 1)) :=
      ⟨fun x y => by
        have vanishes (z : Ext S.X₁ (radical.{u,v} R) (n + 1)) : z = 0 := by
          obtain ⟨t, rfl⟩ := Ext.contravariant_sequence_exact₁ hS _ z
            (Nat.add_comm 1 (n + 1)) (by exact Subsingleton.elim _ _)
          rw [Ext.eq_zero_of_projective t, Ext.comp_zero]
        rw [vanishes x, vanishes y]⟩
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP).2 (ih S.X₁ hExt)

-- Baer's criterion and dimension shifting detect injective dimension on cyclic quotients.
private theorem injectiveDimensionLE_of_cyclic (n : ℕ) (X : ModuleCat.{max u v} R)
    (h : ∀ I : Ideal R, Subsingleton
      (Ext (idealSequence.{u,v} I).X₃ X (n + 1))) :
    HasInjectiveDimensionLE X n := by
  induction n generalizing X with
  | zero =>
    rw [HasInjectiveDimensionLE, zero_add, ← injective_iff_hasInjectiveDimensionLT_one]
    apply (Module.injective_iff_injective_object R X).1
    apply Module.Baer.injective
    intro I g
    let S := idealSequence.{u,v} I
    let hS := idealSequence_shortExact.{u,v} I
    have hI := h I
    let eI : ULift.{v} I ≃ₗ[R] I := ULift.moduleEquiv
    let eR : ULift.{v} R ≃ₗ[R] R := ULift.moduleEquiv
    let G : S.X₁ ⟶ X := ModuleCat.ofHom (g.comp eI.toLinearMap)
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS X (Ext.mk₀ G)
      (rfl : 1 + 0 = 1) (by exact Subsingleton.elim _ _)
    let F := Ext.homEquiv₀ z
    have hF : S.f ≫ F = G := (Ext.mk₀_bijective _ _).1 (by
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
      exact hz)
    refine ⟨F.hom.comp eR.symm.toLinearMap, fun x hx => ?_⟩
    exact congrArg (fun k : S.X₁ ⟶ X => k (eI.symm ⟨x, hx⟩)) hF
  | succ n ih =>
    obtain ⟨p⟩ := EnoughInjectives.presentation X
    let S : ShortComplex (ModuleCat.{max u v} R) :=
      ShortComplex.mk _ _ (Limits.cokernel.condition p.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel p.f }
    apply (hS.hasInjectiveDimensionLT_X₃_iff n p.injective).1
    apply ih S.X₃
    intro I
    have hI := h I
    refine ⟨fun x y => ?_⟩
    have vanishes (z : Ext (idealSequence.{u,v} I).X₃ S.X₃ (n + 1)) : z = 0 := by
      obtain ⟨t, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS z
        (rfl : (n + 1) + 1 = n + 2) (by exact Subsingleton.elim _ _)
      rw [Ext.eq_zero_of_injective t, Ext.zero_comp]
    rw [vanishes x, vanishes y]

private theorem globalBound_iff_radicalBound [IsArtinianRing R] (n : ℕ) :
    (∀ M : ModuleCat.{max u v} R, HasProjectiveDimensionLE M n) ↔
      HasInjectiveDimensionLE (radical.{u,v} R) n := by
  constructor
  · intro h
    apply hasInjectiveDimensionLT_of_enoughProjectives _ (n + 1)
    intro M
    have := h M
    exact HasProjectiveDimensionLT.subsingleton M (n + 1) (n + 1) le_rfl _
  · intro h M
    apply hasProjectiveDimensionLT_of_enoughInjectives M (n + 1)
    intro X
    have hX : HasInjectiveDimensionLE X n := by
      apply injectiveDimensionLE_of_cyclic
      intro I
      let Q := (idealSequence.{u,v} I).X₃
      have hQ : Module.Finite R Q := by
        change Module.Finite R (ULift.{v} (R ⧸ I))
        infer_instance
      have := finite_projectiveDimensionLE_of_ext_radical n Q
        (HasInjectiveDimensionLT.subsingleton (radical.{u,v} R) (n + 1) (n + 1) le_rfl Q)
      exact HasProjectiveDimensionLT.subsingleton Q (n + 1) (n + 1) le_rfl X
    exact HasInjectiveDimensionLT.subsingleton X (n + 1) (n + 1) le_rfl M

end OMA.RadicalDimension

theorem OMA.solution : type_of% @OMA.S_mo_286486.main := by
  intro K A _ _ _ _
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  unfold OMA.S_mo_286486.leftGlobalDimension OMA.S_mo_286486.radicalInjectiveDimension
  refine eq_of_forall_ge_iff fun d => ?_
  induction d with
  | top => simp
  | coe n =>
    have compare (d : WithBot ℕ∞) : d.unbotD 0 ≤ (n : ℕ∞) ↔ d ≤ (n : WithBot ℕ∞) :=
      WithBot.unbotD_le_iff (fun _ => zero_le)
    simp only [iSup_le_iff, compare, projectiveDimension_le_iff, injectiveDimension_le_iff]
    exact OMA.RadicalDimension.globalBound_iff_radicalBound (R := A) n
