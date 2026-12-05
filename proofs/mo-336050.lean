import OMAStatements.S_mo_336050
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OMA.Mo336050


section ModuleLength

variable {R : Type} [CommRing R]

private theorem artinianPow [IsNoetherianRing R] (m : Ideal R) [m.IsMaximal] (n : ℕ) :
    IsArtinianRing (R ⧸ m ^ n) := by
  cases n with
  | zero =>
    have he : m ^ 0 = ⊤ := by simp
    rw [he]
    exact Ring.isArtinian_of_zero_eq_one (Subsingleton.elim _ _)
  | succ n =>
    apply isArtinianRing_iff_krullDimLE_zero.mpr
    refine Ring.KrullDimLE.mk₀ fun p hp => ?_
    let q := Ideal.Quotient.mk (m ^ (n + 1))
    have hp' : (p.comap q).IsPrime := hp.comap q
    have hker : m ^ (n + 1) ≤ p.comap q := by
      simpa only [q, Ideal.mk_ker] using (Ideal.ker_le_comap (f := q) (K := p))
    have hle : m ≤ p.comap q := by
      simpa only [Ideal.radical_pow _ (Nat.succ_ne_zero _),
        (inferInstance : m.IsPrime).radical, hp'.radical] using Ideal.radical_mono hker
    have he := (inferInstance : m.IsMaximal).eq_of_le hp'.ne_top hle
    have hpmax : (p.comap q).IsMaximal := he ▸ (inferInstance : m.IsMaximal)
    have hpker : RingHom.ker q ≤ p.comap q := by simpa only [q, Ideal.mk_ker] using hker
    have hmap := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := q) Ideal.Quotient.mk_surjective hpker
    rwa [Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective] at hmap

variable {A B C : Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

private abbrev modPart (I : Ideal R) (M : Type) [AddCommGroup M] [Module R M] :=
  I • (⊤ : Submodule R M)

private def reduction (I : Ideal R) (f : A →ₗ[R] B) :
    (A ⧸ modPart I A) →ₗ[R] B ⧸ modPart I B :=
  (modPart I A).mapQ (modPart I B) f (Submodule.smul_top_le_comap_smul_top I f)

@[simp] private theorem reduction_mk (I : Ideal R) (f : A →ₗ[R] B) (x : A) :
    reduction I f ((modPart I A).mkQ x) = (modPart I B).mkQ (f x) := rfl

private theorem reduction_exact (I : Ideal R) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (reduction I f) (reduction I g) := by
  intro z
  obtain ⟨y, rfl⟩ := (modPart I B).mkQ_surjective z
  constructor
  · intro hy
    rw [reduction_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    have him : (modPart I B).map g = modPart I C := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
    obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp (him.symm ▸ hy)
    obtain ⟨v, hv⟩ := (h (y - u)).mp (by rw [map_sub, he, sub_self])
    refine ⟨(modPart I A).mkQ v, ?_⟩
    rw [reduction_mk, hv, map_sub]
    have hzu : (modPart I B).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
    rw [hzu, sub_zero]
  · rintro ⟨x, hx⟩
    rw [← hx]
    obtain ⟨v, rfl⟩ := (modPart I A).mkQ_surjective x
    rw [reduction_mk, reduction_mk]
    simp [(h (f v)).mpr ⟨v, rfl⟩]

private theorem reduction_surjective (I : Ideal R) (g : B →ₗ[R] C)
    (hg : Function.Surjective g) : Function.Surjective (reduction I g) := by
  intro z
  obtain ⟨x, rfl⟩ := (modPart I C).mkQ_surjective z
  obtain ⟨y, rfl⟩ := hg x
  exact ⟨(modPart I B).mkQ y, rfl⟩

private theorem finiteLengthReduction [IsNoetherianRing R] (m : Ideal R) [m.IsMaximal] (n : ℕ)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsArtinian R (M ⧸ modPart (m ^ n) M) := by
  let I := m ^ n
  let N := modPart I M
  have ht : Module.IsTorsionBySet R (M ⧸ N) I := by
    intro x r
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.smul_mem_smul r.2 Submodule.mem_top)
  let _ := ht.module
  have : IsArtinianRing (R ⧸ I) := artinianPow m n
  have : Module.Finite (R ⧸ I) (M ⧸ N) :=
    Module.Finite.of_surjective ht.semilinearMap Function.surjective_id
  exact (ht.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr inferInstance

private theorem reductionLengthProd (I : Ideal R) (e : B ≃ₗ[R] A × C) :
    Module.length R (B ⧸ modPart I B) =
      Module.length R (A ⧸ modPart I A) + Module.length R (C ⧸ modPart I C) := by
  let e' : (B ⧸ modPart I B) ≃ₗ[R] ((A × C) ⧸ modPart I (A × C)) := LinearEquiv.ofLinearMap (reduction I e.toLinearMap) (reduction I e.symm.toLinearMap)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := (modPart I (A × C)).mkQ_surjective x
      simp only [LinearMap.comp_apply, reduction_mk, LinearEquiv.coe_coe, e.apply_symm_apply,
        LinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := (modPart I B).mkQ_surjective x
      simp only [LinearMap.comp_apply, reduction_mk, LinearEquiv.coe_coe, e.symm_apply_apply,
        LinearMap.id_apply])
  rw [e'.length_eq]
  let f := LinearMap.inl R A C
  let g := LinearMap.snd R A C
  have hf : Function.Injective (reduction I f) := by
    apply Function.LeftInverse.injective (g := reduction I (LinearMap.fst R A C))
    intro x
    obtain ⟨y, rfl⟩ := (modPart I A).mkQ_surjective x
    rw [reduction_mk, reduction_mk]
    rfl
  exact Module.length_eq_add_of_exact _ _ hf (reduction_surjective I g LinearMap.snd_surjective)
    (reduction_exact I f g .inl_snd LinearMap.snd_surjective)

/-- Length comparison in Artinian quotients gives the injectivity criterion for the first map
of a right exact sequence whose middle module is the direct sum of its outer modules. -/
private theorem injectiveOfRightExact [IsNoetherianRing R] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : Function.Exact f g) (hg : Function.Surjective g) (e : B ≃ₗ[R] A × C)
    [Module.Finite R A] [Module.Finite R B] [Module.Finite R C] : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  change f x = 0 at hx
  change x = 0
  by_contra hn
  let J := (Submodule.span R {x}).annihilator
  have hJ : J ≠ ⊤ := by
    intro he
    have hmem : (1 : R) ∈ J := he.symm ▸ Submodule.mem_top
    exact hn (by simpa using (Submodule.mem_annihilator.mp hmem) x (Submodule.subset_span (by simp)))
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  have hx' : x ∈ (⨅ n : ℕ, modPart (m ^ n) A : Submodule R A) := by
    rw [Submodule.mem_iInf]
    intro n
    let I := m ^ n
    have : IsArtinian R (A ⧸ modPart I A) := finiteLengthReduction m n A
    have : IsArtinian R (B ⧸ modPart I B) := finiteLengthReduction m n B
    have : IsArtinian R (C ⧸ modPart I C) := finiteLengthReduction m n C
    let f' := reduction I f
    let g' := reduction I g
    have hfg := (reduction_exact I f g h hg).linearMap_ker_eq
    have hB := Module.length_eq_add_of_exact g'.ker.subtype g'
      g'.ker.subtype_injective (reduction_surjective I g hg) (by
        rw [LinearMap.exact_iff, Submodule.range_subtype])
    rw [show g'.ker = f'.range from hfg, reductionLengthProd I e] at hB
    have hlen : Module.length R (A ⧸ modPart I A) = Module.length R f'.range := by
      exact WithTop.add_right_cancel (Module.length_ne_top : Module.length R (C ⧸ modPart I C) ≠ ⊤) hB
    have hA := Module.length_eq_add_of_exact f'.ker.subtype f'.rangeRestrict
      f'.ker.subtype_injective f'.surjective_rangeRestrict (by
        rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
    rw [hlen] at hA
    have hz : Module.length R f'.ker = 0 := by
      have : IsArtinian R f'.range := isArtinian_of_submodule_of_artinian _ _ _ inferInstance
      exact ENat.add_left_injective_of_ne_top (Module.length_ne_top : Module.length R f'.range ≠ ⊤)
        (by simpa only [zero_add] using hA.symm)
    have : Subsingleton f'.ker := Module.length_eq_zero_iff.mp hz
    have hinj : Function.Injective f' := LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton
    have hz' : (modPart I A).mkQ x = 0 := hinj (by dsimp only [f']; rw [reduction_mk, hx, map_zero, map_zero])
    exact (Submodule.Quotient.mk_eq_zero _).mp hz'
  -- Krull intersection at a maximal ideal containing the annihilator of the element.
  obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp hx'
  have h : 1 - (r : R) ∈ J := by
    rw [Submodule.mem_annihilator]
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change (1 - (r : R)) • (a • x) = 0
    rw [smul_comm (1 - (r : R)), sub_smul, one_smul, hr, sub_self, smul_zero]
  exact hm.ne_top (m.eq_top_iff_one.mpr (by simpa using m.add_mem (hJm h) r.property))

end ModuleLength

section Noetherian

private abbrev CX (R : Type) [CommRing R] := CochainComplex (ModuleCat.{0} R) ℤ
private abbrev HX (R : Type) [CommRing R] := HomotopyCategory (ModuleCat.{0} R) (.up ℤ)
private abbrev QK (R : Type) [CommRing R] : CX R ⥤ HX R := HomotopyCategory.quotient _ _

private def BoundedFinite {R : Type} [CommRing R] (K : CX R) : Prop :=
  (∀ i, Module.Finite R (K.X i)) ∧ ∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero (K.X i)

private theorem finiteHom {R : Type} [CommRing R] [IsNoetherianRing R]
    {K L : CX R} (hK : BoundedFinite K) (hL : ∀ i, Module.Finite R (L.X i)) :
    Module.Finite R ((QK R).obj K ⟶ (QK R).obj L) := by
  obtain ⟨hK, a, b, hab⟩ := hK
  have (i : ℤ) := hK i
  have (i : ℤ) := hL i
  let e : (K ⟶ L) →ₗ[R] (∀ i : Set.Icc a b, K.X i.1 →ₗ[R] L.X i.1) :=
    { toFun := fun f i => (f.f i.1).hom
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Injective e := by
    intro f g h
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i ∈ Set.Icc a b
    · exact ModuleCat.hom_ext (congrFun h ⟨i, hi⟩)
    · exact (hab i (by simp only [Set.mem_Icc, not_and_or, not_le] at hi; exact hi)).eq_of_src _ _
  have : IsNoetherian R (K ⟶ L) := isNoetherian_of_injective e he
  have : IsNoetherian R ((QK R).obj K ⟶ (QK R).obj L) :=
    isNoetherian_of_surjective ((QK R).mapLinearMap R) (LinearMap.range_eq_top.mpr (QK R).map_surjective)
  exact Module.finite_def.mpr (IsNoetherian.noetherian ⊤)

private theorem finiteShift {R : Type} [CommRing R] {K : CX R}
    (hK : BoundedFinite K) (n : ℤ) : BoundedFinite (K⟦n⟧) := by
  obtain ⟨h, a, b, hbounds⟩ := hK
  refine ⟨fun i => h (i + n), a - n, b - n, ?_⟩
  intro i hi
  exact hbounds (i + n) (by omega)

private theorem noetherianSplit {R : Type} [CommRing R] [IsNoetherianRing R]
    {K L M : CX R} (hK : BoundedFinite K) (hL : BoundedFinite L) (hM : BoundedFinite M)
    (f : (QK R).obj K ⟶ (QK R).obj L) (g : (QK R).obj L ⟶ (QK R).obj M)
    (h : (QK R).obj M ⟶ ((QK R).obj K)⟦(1 : ℤ)⟧)
    (hd : Triangle.mk f g h ∈ distTriang (HX R))
    (e : (QK R).obj L ≅ (QK R).obj K ⊞ (QK R).obj M) : h = 0 := by
  let T := Triangle.mk f g h
  let P := (QK R).obj M
  let Φ (X : HX R) := ∀ u : X ⟶ (QK R).obj M, u ≫ h = 0
  have isoInv {X Y : HX R} (i : X ≅ Y) : Φ X → Φ Y := by
    intro hX u
    have hu := hX (i.hom ≫ u)
    simpa [Category.assoc] using congrArg (fun v => i.inv ≫ v) hu
  have step (N : CX R) (hN : BoundedFinite N) (hs : Φ ((QK R).obj N)) :
      Φ (((QK R).obj N)⟦(1 : ℤ)⟧) := by
    let X := (QK R).obj N
    let F := (linearCoyoneda R (HX R)).obj (Opposite.op X)
    have : Module.Finite R (X ⟶ (QK R).obj K) := finiteHom hN hK.1
    have : Module.Finite R (X ⟶ (QK R).obj L) := finiteHom hN hL.1
    have : Module.Finite R (X ⟶ (QK R).obj M) := finiteHom hN hM.1
    have : F.Additive := inferInstanceAs (((linearCoyoneda R (HX R)).obj (Opposite.op X)).Additive)
    have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
    let ie := F.mapIso e ≪≫ F.mapBiprod _ _ ≪≫ ModuleCat.biprodIsoProd _ _
    have hex : Function.Exact (Linear.rightComp R X f) (Linear.rightComp R X g) := by
      intro u
      change u ≫ g = 0 ↔ ∃ v, v ≫ f = u
      constructor
      · intro hu
        obtain ⟨v, hv⟩ := T.coyoneda_exact₂ hd u hu
        exact ⟨v, hv.symm⟩
      · rintro ⟨v, rfl⟩
        have hh : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ T hd
        rw [Category.assoc, hh, comp_zero]
    have hsurj : Function.Surjective (Linear.rightComp R X g) := by
      intro u
      change ∃ v, v ≫ g = u
      obtain ⟨v, hv⟩ := T.coyoneda_exact₃ hd u (hs u)
      exact ⟨v, hv.symm⟩
    have hinj : Function.Injective (Linear.rightComp R X f) :=
      injectiveOfRightExact _ _ hex hsurj ie.toLinearEquiv
    intro u
    let S := shiftFunctor (HX R) (1 : ℤ)
    obtain ⟨v, hv⟩ := S.map_surjective (u ≫ h)
    have hv₀ : v ≫ f = 0 := by
      apply S.map_injective
      rw [S.map_comp, hv, S.map_zero, Category.assoc]
      have hh : h ≫ S.map f = 0 := comp_distTriang_mor_zero₃₁ T hd
      rw [hh, comp_zero]
    have hvz : v = 0 := hinj (by simpa using hv₀)
    rw [← hv, hvz, S.map_zero]
  -- Vanishing propagates from high degrees, where the shifted supports are disjoint.
  have descend (n : ℕ) (hn : Φ ((QK R).obj (M⟦(-(n : ℤ))⟧))) : Φ P := by
    induction n with
    | zero =>
      exact isoInv ((QK R).mapIso ((shiftFunctorZero (CX R) ℤ).app M)) (by simpa using hn)
    | succ n ih =>
      apply ih
      let a : ℤ := -(↑(n+1) : ℤ)
      have ha : a + 1 = -(n : ℤ) := by dsimp [a]; omega
      let α := (shiftFunctorAdd' (CX R) a 1 (-(n : ℤ)) ha).app M
      exact isoInv (((QK R).commShiftIso (1 : ℤ)).symm.app (M⟦a⟧) ≪≫
        (QK R).mapIso α.symm) (step _ (finiteShift hM a) hn)
  obtain ⟨_, a, b, hab⟩ := hM
  let n : ℕ := (b - a + 1).toNat
  have hn : Φ ((QK R).obj (M⟦(-(n : ℤ))⟧)) := by
    intro u
    obtain ⟨u, rfl⟩ := (QK R).map_surjective u
    have hu : u = 0 := by
      apply HomologicalComplex.Hom.ext
      funext i
      by_cases hi : i ≤ b
      · apply (hab (i - n) (Or.inl (by dsimp [n]; omega))).eq_of_src
      · apply (hab i (Or.inr (by omega))).eq_of_tgt
    rw [hu, Functor.map_zero, zero_comp]
  simpa using descend n hn (𝟙 P)

end Noetherian

section Lattices

open scoped BigOperators

variable {R : Type} [CommRing R]

/-- A choice of a finite free module and a retraction onto the given module. -/
private structure Frame (M : ModuleCat.{0} R) where
  n : ℕ
  p : (Fin n → R) →ₗ[R] M
  i : M →ₗ[R] Fin n → R
  pi : ∀ x, p (i x) = x

private noncomputable def Frame.ofFinite (M : ModuleCat.{0} R)
    [Module.Finite R M] [Module.Projective R M] : Frame M := by
  choose n p i _ _ h using Module.Finite.exists_comp_eq_id_of_projective R M
  exact ⟨n, p, i, LinearMap.ext_iff.mp h⟩

private def Frame.gen {M : ModuleCat.{0} R} (P : Frame M) (j : Fin P.n) : M :=
  P.p (Pi.single j 1)

private theorem Frame.expand {M : ModuleCat.{0} R} (P : Frame M) (x : M) :
    ∑ j, P.i x j • P.gen j = x := by
  have h : (∑ j, P.i x j • (Pi.single j (1 : R))) = P.i x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [Frame.gen, map_sum, map_smul] using (congrArg P.p h).trans (P.pi x)

variable (S : Subalgebra ℤ R)

local instance (M : ModuleCat.{0} R) : Module S M := Module.compHom M (algebraMap S R)

/-- Elements whose coordinates in the chosen free module belong to the subalgebra. -/
private def Frame.lattice {M : ModuleCat.{0} R} (P : Frame M) :
    Submodule S M where
  carrier := {x | ∀ j, P.i x j ∈ S}
  zero_mem' := by simp
  add_mem' hx hy := by
    intro j
    simp only [map_add, Pi.add_apply]
    exact S.add_mem (hx j) (hy j)
  smul_mem' a x hx := by
    intro j
    change P.i ((a : R) • x) j ∈ S
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact S.mul_mem a.2 (hx j)

private abbrev Frame.model {M : ModuleCat.{0} R} (P : Frame M) : ModuleCat.{0} S :=
  ModuleCat.of S (P.lattice S)

private theorem Frame.finite {M : ModuleCat.{0} R} (P : Frame M) [IsNoetherianRing S] :
    Module.Finite S (P.model S) := by
  let e : P.lattice S →ₗ[S] (Fin P.n → S) :=
    { toFun := fun x j => ⟨P.i x.1 j, x.2 j⟩
      map_add' := by intros; ext; simp [Pi.add_apply]
      map_smul' := by intros; ext; change P.i ((_ : R) • _) _ = _; simp [Pi.smul_apply, smul_eq_mul] }
  have : IsNoetherian S (P.lattice S) := isNoetherian_of_injective e (by
    intro x y h
    apply Subtype.ext
    have he : P.i x.1 = P.i y.1 := funext fun j => congrArg Subtype.val (congrFun h j)
    exact (P.pi x.1).symm.trans ((congrArg P.p he).trans (P.pi y.1)))
  exact Module.finite_def.mpr (IsNoetherian.noetherian ⊤)

private def Frame.coeffs {M N : ModuleCat.{0} R} (P : Frame M) (Q : Frame N) (f : M ⟶ N) : Set R :=
  Set.range fun ij : Fin P.n × Fin Q.n => Q.i (f (P.gen ij.1)) ij.2

private def Frame.lift {M N : ModuleCat.{0} R} (P : Frame M) (Q : Frame N) (f : M ⟶ N)
    (hf : P.coeffs Q f ⊆ S) : P.model S ⟶ Q.model S := by
  let fs : M →ₗ[S] N :=
    { toFun := f.hom
      map_add' := f.hom.map_add
      map_smul' a x := by
        change f.hom ((a : R) • x) = (a : R) • f.hom x
        exact f.hom.map_smul _ _ }
  exact ModuleCat.ofHom <| fs.restrict (by
    intro x hx k
    change Q.i (f.hom x) k ∈ S
    nth_rw 1 [← P.expand x]
    rw [map_sum, map_sum, Finset.sum_apply]
    refine S.sum_mem ?_
    intro j hj
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact S.mul_mem (hx j) (hf ⟨(j, k), rfl⟩))

@[simp] private theorem Frame.lift_apply {M N : ModuleCat.{0} R} (P : Frame M) (Q : Frame N)
    (f : M ⟶ N) (hf : P.coeffs Q f ⊆ S) (x : P.model S) :
    ((P.lift S Q f hf x : Q.lattice S)).1 = f x.1 := rfl

/-- Elements whose coordinates in the chosen free module belong to the subalgebra. -/
private def Frame.latticeGen {M : ModuleCat.{0} R} (P : Frame M)
    (hP : P.coeffs P (𝟙 M) ⊆ S) (j : Fin P.n) : P.lattice S :=
  ⟨P.gen j, fun k => hP ⟨(j, k), rfl⟩⟩

private def Frame.extend {M N : ModuleCat.{0} R} {P : Frame M} {Q : Frame N}
    (hP : P.coeffs P (𝟙 M) ⊆ S) (f : P.model S ⟶ Q.model S) : M ⟶ N :=
  ModuleCat.ofHom <| (∑ j, (LinearMap.proj j : (Fin P.n → R) →ₗ[R] R).smulRight
    (f (P.latticeGen S hP j)).1).comp P.i

@[simp] private theorem Frame.extend_apply {M N : ModuleCat.{0} R} {P : Frame M} {Q : Frame N}
    (hP : P.coeffs P (𝟙 M) ⊆ S) (f : P.model S ⟶ Q.model S) (x : P.model S) :
    Frame.extend S hP f x.1 = (f x).1 := by
  have he : ∑ j, (⟨P.i x.1 j, x.2 j⟩ : S) • P.latticeGen S hP j = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact P.expand x.1
  change (∑ j, (LinearMap.proj j : (Fin P.n → R) →ₗ[R] R).smulRight
    (f (P.latticeGen S hP j)).1) (P.i x.1) = (f x).1
  calc
    _ = (f (∑ j, (⟨P.i x.1 j, x.2 j⟩ : S) • P.latticeGen S hP j)).1 := by
      change _ = (f.hom (∑ j, (⟨P.i x.1 j, x.2 j⟩ : S) • P.latticeGen S hP j)).1
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        map_sum, map_smul, Submodule.coe_sum]
      rfl
    _ = _ := congrArg (fun y : P.model S => (f y).1) he

private theorem Frame.hom_ext {M N : ModuleCat.{0} R} {P : Frame M}
    (hP : P.coeffs P (𝟙 M) ⊆ S) {f g : M ⟶ N} (h : ∀ x : P.lattice S, f x.1 = g x.1) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [← P.expand x, map_sum, map_sum]
  simp only [map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (P.i x j • ·) (h (P.latticeGen S hP j))

private theorem finiteCoeffs {α : Type} {X Y : α → ModuleCat.{0} R}
    (P : ∀ a, Frame (X a)) (Q : ∀ a, Frame (Y a)) (f : ∀ a, X a ⟶ Y a)
    (hs : Set.Finite {a | f a ≠ 0}) : Set.Finite (⋃ a, (P a).coeffs (Q a) (f a)) := by
  have h : (⋃ a, (P a).coeffs (Q a) (f a)) ⊆
      {0} ∪ ⋃ a ∈ {a | f a ≠ 0}, (P a).coeffs (Q a) (f a) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    by_cases hz : f a = 0
    · left
      rcases ha with ⟨ij, rfl⟩
      simp [hz]
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, hz, ha⟩)
  exact ((Set.finite_singleton _).union (hs.biUnion fun a ha => Set.finite_range _)).subset h

private theorem finiteSupport₁ {K : CX R} (hK : BoundedFinite K) {Y : ℤ → ModuleCat.{0} R}
    (f : ∀ i, K.X i ⟶ Y i) : Set.Finite {i | f i ≠ 0} := by
  obtain ⟨_, a, b, hab⟩ := hK
  apply (Set.finite_Icc a b).subset
  intro i hi
  by_contra hb
  exact hi ((hab i (by simp only [Set.mem_Icc, not_and_or, not_le] at hb; exact hb)).eq_of_src _ _)

private theorem finiteSupport₂ {K L : CX R} (hK : BoundedFinite K) (hL : BoundedFinite L)
    (f : ∀ i j, K.X i ⟶ L.X j) : Set.Finite {p : ℤ × ℤ | f p.1 p.2 ≠ 0} := by
  obtain ⟨_, a, b, hab⟩ := hK
  obtain ⟨_, c, d, hcd⟩ := hL
  apply ((Set.finite_Icc a b).prod (Set.finite_Icc c d)).subset
  intro i hi
  constructor
  · by_contra hb
    exact hi ((hab i.1 (by simp only [Set.mem_Icc, not_and_or, not_le] at hb; exact hb)).eq_of_src _ _)
  · by_contra hd
    exact hi ((hcd i.2 (by simp only [Set.mem_Icc, not_and_or, not_le] at hd; exact hd)).eq_of_tgt _ _)

end Lattices

section ComplexModels

open HomologicalComplex

variable {R : Type} [CommRing R] (S : Subalgebra ℤ R)

local instance (M : ModuleCat.{0} R) : Module S M := Module.compHom M (algebraMap S R)

private abbrev ComplexFrame (K : CX R) := ∀ n : ℤ, Frame (K.X n)

private abbrev PairCoeffs {K L : CX R} (P : ComplexFrame K) (Q : ComplexFrame L)
    (f : ∀ i j, K.X i ⟶ L.X j) : Set R :=
  ⋃ w : ℤ × ℤ, (P w.1).coeffs (Q w.2) (f w.1 w.2)

private theorem pairCoeffs_finite {K L : CX R} (hK : BoundedFinite K) (hL : BoundedFinite L)
    (P : ComplexFrame K) (Q : ComplexFrame L) (f : ∀ i j, K.X i ⟶ L.X j) :
    (PairCoeffs P Q f).Finite :=
  finiteCoeffs (fun w : ℤ × ℤ => P w.1) (fun w => Q w.2) (fun w => f w.1 w.2)
    (finiteSupport₂ hK hL f)

private abbrev MapCoeffs {K L : CX R} (P : ComplexFrame K) (Q : ComplexFrame L)
    (f : K ⟶ L) : Set R := ⋃ i, (P i).coeffs (Q i) (f.f i)

private theorem mapCoeffs_finite {K L : CX R} (hK : BoundedFinite K)
    (P : ComplexFrame K) (Q : ComplexFrame L) (f : K ⟶ L) : (MapCoeffs P Q f).Finite :=
  finiteCoeffs P Q f.f (finiteSupport₁ hK f.f)

private theorem subset_pairCoeffs {K L : CX R} (P : ComplexFrame K) (Q : ComplexFrame L)
    (f : ∀ i j, K.X i ⟶ L.X j) (i j : ℤ) :
    (P i).coeffs (Q j) (f i j) ⊆ PairCoeffs P Q f :=
  Set.subset_iUnion (fun w : ℤ × ℤ => (P w.1).coeffs (Q w.2) (f w.1 w.2)) (i, j)

private def modelComplex {K : CX R} (P : ComplexFrame K) (hP : PairCoeffs P P K.d ⊆ S) : CX S where
  X i := (P i).model S
  d i j := (P i).lift S (P j) (K.d i j) ((subset_pairCoeffs P P K.d i j).trans hP)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change K.d i j x.1 = 0
    simp [K.shape _ _ hij]
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (K.d i j ≫ K.d j k) x.1 = 0
    simp

private theorem boundedModel [IsNoetherianRing S] {K : CX R} (P : ComplexFrame K)
    (hP : PairCoeffs P P K.d ⊆ S) (hK : BoundedFinite K) : BoundedFinite (modelComplex S P hP) := by
  obtain ⟨_, a, b, hab⟩ := hK
  refine ⟨fun i => (P i).finite S, a, b, fun i hi => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (𝟙 (K.X i)) x.1 = 0
  simp [(IsZero.iff_id_eq_zero _).mp (hab i hi)]

private def modelMap {K L : CX R} {P : ComplexFrame K} {Q : ComplexFrame L}
    {hP : PairCoeffs P P K.d ⊆ S} {hQ : PairCoeffs Q Q L.d ⊆ S}
    (f : K ⟶ L) (hf : MapCoeffs P Q f ⊆ S) : modelComplex S P hP ⟶ modelComplex S Q hQ where
  f i := (P i).lift S (Q i) (f.f i) ((Set.subset_iUnion _ i).trans hf)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (f.f i ≫ L.d i j) x.1 = (K.d i j ≫ f.f j) x.1
    rw [f.comm]

private def modelHomotopy {K L : CX R} {P : ComplexFrame K} {Q : ComplexFrame L}
    {hP : PairCoeffs P P K.d ⊆ S} {hQ : PairCoeffs Q Q L.d ⊆ S}
    {f g : K ⟶ L} {f' g' : modelComplex S P hP ⟶ modelComplex S Q hQ}
    (H : Homotopy f g) (hH : PairCoeffs P Q H.hom ⊆ S)
    (hf : ∀ i (x : (P i).model S), (f'.f i x).1 = f.f i x.1)
    (hg : ∀ i (x : (P i).model S), (g'.f i x).1 = g.f i x.1) : Homotopy f' g' where
  hom i j := (P i).lift S (Q j) (H.hom i j) ((subset_pairCoeffs P Q H.hom i j).trans hH)
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change H.hom i j x.1 = 0
    simp [H.zero i j hij]
  comm i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (f'.f i x).1 = ((dNext i H.hom + prevD i H.hom) x.1) + (g'.f i x).1
    calc
      _ = f.f i x.1 := hf i x
      _ = (dNext i H.hom + prevD i H.hom) x.1 + g.f i x.1 :=
        congrArg (fun m : K.X i ⟶ L.X i => m x.1) (H.comm i)
      _ = _ := congrArg ((dNext i H.hom + prevD i H.hom) x.1 + ·) (hg i x).symm

private def extendNullhomotopy {K L : CX R} {P : ComplexFrame K} {Q : ComplexFrame L}
    {hP : PairCoeffs P P K.d ⊆ S} {hQ : PairCoeffs Q Q L.d ⊆ S}
    (hid : ∀ i, (P i).coeffs (P i) (𝟙 (K.X i)) ⊆ S)
    (f : K ⟶ L) (hf : MapCoeffs P Q f ⊆ S)
    (H : Homotopy (modelMap S (hP := hP) (hQ := hQ) f hf) 0) : Homotopy f 0 where
  hom i j := Frame.extend S (hid i) (H.hom i j)
  zero i j hij := by
    apply Frame.hom_ext S (hid i)
    intro x
    exact (Frame.extend_apply S (hid i) (H.hom i j) x).trans
      (congrArg (fun m : (P i).model S ⟶ (Q j).model S => (m x).1) (H.zero i j hij))
  comm i := by
    apply Frame.hom_ext S (hid i)
    intro x
    have hnext : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hprev : (ComplexShape.up ℤ).Rel (i - 1) i := by
      change i - 1 + 1 = i
      omega
    rw [dNext_eq _ hnext, prevD_eq _ hprev]
    have he := H.comm i
    rw [dNext_eq _ hnext, prevD_eq _ hprev] at he
    have he' := congrArg (fun u : (P i).model S ⟶ (Q i).model S => (u x).1) he
    let y : (P (i+1)).model S := (modelComplex S P hP).d i (i + 1) x
    change f.f i x.1 =
      Frame.extend S (hid (i + 1)) (H.hom (i + 1) i) y.1 +
      L.d (i - 1) i (Frame.extend S (hid i) (H.hom i (i - 1)) x.1) + 0
    exact he'.trans (congrArg₂ (fun a b => a + b + 0)
      (Frame.extend_apply S (hid (i+1)) (H.hom (i+1) i) y).symm
      (congrArg (L.d (i-1) i) (Frame.extend_apply S (hid i) (H.hom i (i-1)) x).symm))

end ComplexModels

section Descent

open HomologicalComplex CochainComplex

variable {R : Type} [CommRing R]

private theorem finiteBiprodOfIso {M A B : ModuleCat.{0} R} [Module.Finite R A] [Module.Finite R B]
    (e : M ≅ A ⊞ B) : Module.Finite R M :=
  Module.Finite.equiv (e ≪≫ ModuleCat.biprodIsoProd A B).toLinearEquiv.symm

private theorem projectiveBiprodOfIso {M A B : ModuleCat.{0} R}
    [Module.Projective R A] [Module.Projective R B] (e : M ≅ A ⊞ B) : Module.Projective R M := by
  have : Module.Projective R (A × B) := inferInstance
  exact Module.Projective.of_equiv (e ≪≫ ModuleCat.biprodIsoProd A B).toLinearEquiv.symm

private theorem boundedBiprod {K L : CX R} (hK : BoundedFinite K) (hL : BoundedFinite L) :
    BoundedFinite (K ⊞ L) := by
  obtain ⟨hK, a, b, hab⟩ := hK
  obtain ⟨hL, c, d, hcd⟩ := hL
  have e (i : ℤ) : (K ⊞ L).X i ≅ K.X i ⊞ L.X i := (eval (ModuleCat R) (.up ℤ) i).mapBiprod K L
  have (i : ℤ) := hK i
  have (i : ℤ) := hL i
  refine ⟨fun i => finiteBiprodOfIso (e i), min a c, max b d, fun i hi => ?_⟩
  exact (e i).isZero_iff.mpr ((biprod_isZero_iff _ _).mpr ⟨hab i (by omega), hcd i (by omega)⟩)

private theorem boundedCone {K L : CX R} (hK : BoundedFinite K) (hL : BoundedFinite L)
    (f : K ⟶ L) : BoundedFinite (mappingCone f) := by
  obtain ⟨hK, a, b, hab⟩ := hK
  obtain ⟨hL, c, d, hcd⟩ := hL
  have (i : ℤ) := hK i
  have (i : ℤ) := hL i
  refine ⟨fun i => finiteBiprodOfIso (homotopyCofiber.XIsoBiprod f i (i + 1) rfl),
    min (a - 1) c, max (b - 1) d, fun i hi => ?_⟩
  exact (mappingCone.isZero_X_iff f i).mpr ⟨hab (i+1) (by omega), hcd i (by omega)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem splitCone {K L : CX R} (hK : BoundedFinite K) (hL : BoundedFinite L)
    (pK : ∀ i, Module.Projective R (K.X i)) (pL : ∀ i, Module.Projective R (L.X i))
    (f : K ⟶ L) (e : (QK R).obj L ≅ (QK R).obj K ⊞ (QK R).obj (mappingCone f)) :
    (mappingCone.triangleh f).mor₃ = 0 := by
  classical
  let C := mappingCone f
  let D := K⟦(1 : ℤ)⟧
  let E := K ⊞ C
  have hC : BoundedFinite C := boundedCone hK hL f
  have hD : BoundedFinite D := finiteShift hK 1
  have hE : BoundedFinite E := boundedBiprod hK hC
  have (i : ℤ) := hK.1 i
  have (i : ℤ) := hL.1 i
  have (i : ℤ) := hC.1 i
  have (i : ℤ) := hE.1 i
  have (i : ℤ) := pK i
  have (i : ℤ) := pL i
  have (i : ℤ) : Module.Projective R (C.X i) :=
    projectiveBiprodOfIso (homotopyCofiber.XIsoBiprod f i (i + 1) rfl)
  have (i : ℤ) : Module.Projective R (E.X i) :=
    projectiveBiprodOfIso (show E.X i ≅ K.X i ⊞ C.X i from
      (eval (ModuleCat R) (.up ℤ) i).mapBiprod K C)
  let PK : ComplexFrame K := fun i => Frame.ofFinite (K.X i)
  let PL : ComplexFrame L := fun i => Frame.ofFinite (L.X i)
  let PC : ComplexFrame C := fun i => Frame.ofFinite (C.X i)
  let PD : ComplexFrame D := fun i => PK (i + 1)
  let PE : ComplexFrame E := fun i => Frame.ofFinite (E.X i)
  let sc := mappingCone.triangleRotateShortComplex f
  let g : L ⟶ C := sc.f
  let p : C ⟶ D := sc.g
  let r (i : ℤ) : C.X i ⟶ L.X i := (mappingCone.triangleRotateShortComplexSplitting f i).r
  let s (i : ℤ) : D.X i ⟶ C.X i := (mappingCone.triangleRotateShortComplexSplitting f i).s
  let i₁ : K ⟶ E := biprod.inl
  let i₂ : C ⟶ E := biprod.inr
  let p₁ : E ⟶ K := biprod.fst
  let p₂ : E ⟶ C := biprod.snd
  have : PreservesBinaryBiproducts (QK R) := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let e' := e ≪≫ ((QK R).mapBiprod K C).symm
  obtain ⟨u, hu⟩ := (QK R).map_surjective e'.hom
  obtain ⟨v, hv⟩ := (QK R).map_surjective e'.inv
  let U := HomotopyCategory.homotopyOfEq (u ≫ v) (𝟙 L) (by
    change (QK R).map (u ≫ v) = (QK R).map (𝟙 L)
    rw [(QK R).map_comp, hu, hv, (QK R).map_id, e'.hom_inv_id])
  let V := HomotopyCategory.homotopyOfEq (v ≫ u) (𝟙 E) (by
    change (QK R).map (v ≫ u) = (QK R).map (𝟙 E)
    rw [(QK R).map_comp, hu, hv, (QK R).map_id]
    exact e'.inv_hom_id)
  -- The cone splitting and the biproduct equivalence descend with their homotopies.
  let W := [PairCoeffs PK PK K.d, PairCoeffs PL PL L.d, PairCoeffs PC PC C.d,
    PairCoeffs PD PD D.d, PairCoeffs PE PE E.d, MapCoeffs PL PC g, MapCoeffs PC PD p,
    (⋃ i, (PC i).coeffs (PL i) (r i)), (⋃ i, (PD i).coeffs (PC i) (s i)),
    MapCoeffs PK PE i₁, MapCoeffs PC PE i₂, MapCoeffs PE PK p₁, MapCoeffs PE PC p₂,
    MapCoeffs PL PE u, MapCoeffs PE PL v, PairCoeffs PL PL U.hom, PairCoeffs PE PE V.hom,
    MapCoeffs PC PC (𝟙 C)]
  have hW (t : Set R) (ht : t ∈ W) : t.Finite := by
    simp only [W, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact pairCoeffs_finite hK hK PK PK _
    · exact pairCoeffs_finite hL hL PL PL _
    · exact pairCoeffs_finite hC hC PC PC _
    · exact pairCoeffs_finite hD hD PD PD _
    · exact pairCoeffs_finite hE hE PE PE _
    · exact mapCoeffs_finite hL PL PC _
    · exact mapCoeffs_finite hC PC PD _
    · exact finiteCoeffs _ _ _ (finiteSupport₁ hC r)
    · exact finiteCoeffs _ _ _ (finiteSupport₁ hD s)
    · exact mapCoeffs_finite hK PK PE _
    · exact mapCoeffs_finite hC PC PE _
    · exact mapCoeffs_finite hE PE PK _
    · exact mapCoeffs_finite hE PE PC _
    · exact mapCoeffs_finite hL PL PE _
    · exact mapCoeffs_finite hE PE PL _
    · exact pairCoeffs_finite hL hL PL PL _
    · exact pairCoeffs_finite hE hE PE PE _
    · exact mapCoeffs_finite hC PC PC _
  let w : Set R := ⋃ t ∈ {t | t ∈ W}, t
  have hw : w.Finite := W.finite_toSet.biUnion hW
  let S := Algebra.adjoin ℤ w
  have hS (t : Set R) (ht : t ∈ W) : t ⊆ S := fun x hx =>
    Algebra.subset_adjoin (Set.mem_iUnion₂.mpr ⟨t, ht, hx⟩)
  have : Algebra.FiniteType ℤ S := (Subalgebra.fg_iff_finiteType S).mp
    ⟨hw.toFinset, by simp [S, Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have hsAt (j : Fin W.length) : W[j.val] ⊆ S := hS _ (List.getElem_mem j.isLt)
  let k := modelComplex S PK (hsAt ⟨0, by change 0 < 18; decide⟩)
  let l := modelComplex S PL (hsAt ⟨1, by change 1 < 18; decide⟩)
  let c := modelComplex S PC (hsAt ⟨2, by change 2 < 18; decide⟩)
  let d := modelComplex S PD (hsAt ⟨3, by change 3 < 18; decide⟩)
  let z := modelComplex S PE (hsAt ⟨4, by change 4 < 18; decide⟩)
  let g₀ : l ⟶ c := modelMap S g (hsAt ⟨5, by change 5 < 18; decide⟩)
  let p₀ : c ⟶ d := modelMap S p (hsAt ⟨6, by change 6 < 18; decide⟩)
  let i₁₀ : k ⟶ z := modelMap S i₁ (hsAt ⟨9, by change 9 < 18; decide⟩)
  let i₂₀ : c ⟶ z := modelMap S i₂ (hsAt ⟨10, by change 10 < 18; decide⟩)
  let p₁₀ : z ⟶ k := modelMap S p₁ (hsAt ⟨11, by change 11 < 18; decide⟩)
  let p₂₀ : z ⟶ c := modelMap S p₂ (hsAt ⟨12, by change 12 < 18; decide⟩)
  let u₀ : l ⟶ z := modelMap S u (hsAt ⟨13, by change 13 < 18; decide⟩)
  let v₀ : z ⟶ l := modelMap S v (hsAt ⟨14, by change 14 < 18; decide⟩)
  let bc : BinaryBicone k c :=
    { pt := z, fst := p₁₀, snd := p₂₀, inl := i₁₀, inr := i₂₀
      inl_fst := by
        apply HomologicalComplex.Hom.ext
        funext j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg (fun m : K ⟶ K => m.f j x.1) biprod.inl_fst
      inl_snd := by
        apply HomologicalComplex.Hom.ext
        funext j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg (fun m : K ⟶ C => m.f j x.1) biprod.inl_snd
      inr_fst := by
        apply HomologicalComplex.Hom.ext
        funext j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg (fun m : C ⟶ K => m.f j x.1) biprod.inr_fst
      inr_snd := by
        apply HomologicalComplex.Hom.ext
        funext j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg (fun m : C ⟶ C => m.f j x.1) biprod.inr_snd }
  have hbc : bc.fst ≫ bc.inl + bc.snd ≫ bc.inr = 𝟙 bc.pt := by
    apply HomologicalComplex.Hom.ext
    funext j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun m : E ⟶ E => m.f j x.1) biprod.total
  let isoBin : z ≅ k ⊞ c := (isBinaryBilimitOfTotal bc hbc).isLimit.conePointUniqueUpToIso
    (BinaryBiproduct.isLimit k c)
  let homEq : (QK S).obj l ≅ (QK S).obj z :=
    { hom := (QK S).map u₀, inv := (QK S).map v₀
      hom_inv_id := by
        rw [← (QK S).map_comp, ← (QK S).map_id]
        exact HomotopyCategory.eq_of_homotopy _ _
          (modelHomotopy S U (hsAt ⟨15, by change 15 < 18; decide⟩) (by intros; rfl) (by intros; rfl))
      inv_hom_id := by
        rw [← (QK S).map_comp, ← (QK S).map_id]
        exact HomotopyCategory.eq_of_homotopy _ _
          (modelHomotopy S V (hsAt ⟨16, by change 16 < 18; decide⟩) (by intros; rfl) (by intros; rfl)) }
  let sc₀ := ShortComplex.mk g₀ p₀ (by
    apply HomologicalComplex.Hom.ext
    funext j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun m : L ⟶ D => m.f j x.1) sc.zero)
  let split₀ (i : ℤ) : (sc₀.map (eval (ModuleCat S) (.up ℤ) i)).Splitting :=
    { r := (PC i).lift S (PL i) (r i) (fun x hx => hsAt ⟨7, by change 7 < 18; decide⟩ (Set.mem_iUnion.mpr ⟨i, hx⟩))
      s := (PD i).lift S (PC i) (s i) (fun x hx => hsAt ⟨8, by change 8 < 18; decide⟩ (Set.mem_iUnion.mpr ⟨i, hx⟩))
      f_r := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg (fun m : L.X i ⟶ L.X i => m x.1)
          (mappingCone.triangleRotateShortComplexSplitting f i).f_r
      s_g := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg (fun m : D.X i ⟶ D.X i => m x.1)
          (mappingCone.triangleRotateShortComplexSplitting f i).s_g
      id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact congrArg (fun m : C.X i ⟶ C.X i => m x.1)
          (mappingCone.triangleRotateShortComplexSplitting f i).id }
  let T₀ := (trianglehOfDegreewiseSplit sc₀ split₀).invRotate
  have hd₀ : T₀ ∈ distTriang (HX S) := inv_rot_of_distTriang _
    ((HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).mpr
      ⟨sc₀, split₀, ⟨Iso.refl _⟩⟩)
  have hk : BoundedFinite k := boundedModel S PK _ hK
  have hl : BoundedFinite l := boundedModel S PL _ hL
  have hc : BoundedFinite c := boundedModel S PC _ hC
  have hd : BoundedFinite d := boundedModel S PD _ hD
  let dIso : d ≅ k⟦(1 : ℤ)⟧ := HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) (by
    intro i j _
    simp only [Iso.refl_hom, CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change -(K.d (i+1) (j+1) x.1) = D.d i j x.1
    have hdd : D.d i j = -K.d (i + 1) (j + 1) := by simp [D, Int.negOnePow_one]
    exact (congrArg (fun m : K.X (i + 1) ⟶ K.X (j + 1) => m x.1) hdd).symm)
  let dk : (QK S).obj k ≅ T₀.obj₁ :=
    (shiftEquiv (HX S) (1 : ℤ)).unitIso.app _ ≪≫
      (CategoryTheory.shiftFunctor (HX S) (-1 : ℤ)).mapIso
        (((QK S).commShiftIso (1 : ℤ)).symm.app k ≪≫ (QK S).mapIso dIso.symm)
  have : PreservesBinaryBiproducts (QK S) := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let he : T₀.obj₂ ≅ T₀.obj₁ ⊞ T₀.obj₃ := homEq ≪≫ (QK S).mapIso isoBin ≪≫
    (QK S).mapBiprod k c ≪≫ biprod.mapIso dk (Iso.refl _)
  let a : (QK S).obj (d⟦(-1 : ℤ)⟧) ≅ T₀.obj₁ := ((QK S).commShiftIso (-1 : ℤ)).app d
  let shift := CategoryTheory.shiftFunctor (HX S) (1 : ℤ)
  let t₁ := a.hom ≫ T₀.mor₁
  let t₃ := T₀.mor₃ ≫ shift.map a.inv
  let t := Triangle.mk t₁ T₀.mor₂ t₃
  let it : t ≅ T₀ := Triangle.isoMk t T₀ a (Iso.refl _) (Iso.refl _)
    (by change t₁ ≫ 𝟙 _ = a.hom ≫ T₀.mor₁; exact Category.comp_id _)
    (by change T₀.mor₂ ≫ 𝟙 _ = 𝟙 _ ≫ T₀.mor₂; rw [Category.comp_id, Category.id_comp])
    (by
      change (T₀.mor₃ ≫ shift.map a.inv) ≫ shift.map a.hom = 𝟙 _ ≫ T₀.mor₃
      rw [Category.assoc, ← shift.map_comp, a.inv_hom_id, shift.map_id, Category.comp_id, Category.id_comp])
  have ht : t ∈ distTriang (HX S) := isomorphic_distinguished _ hd₀ _ it
  have ht₃ : t₃ = 0 := noetherianSplit (finiteShift hd (-1)) hl hc t₁ T₀.mor₂ t₃ ht
    (he ≪≫ biprod.mapIso a.symm (Iso.refl _))
  have hp₀ : (QK S).map p₀ = 0 := by
    have hz : T₀.mor₃ = 0 := (cancel_mono (shift.map a.inv)).mp (ht₃.trans (by exact zero_comp.symm))
    let b := (shiftEquiv (HX S) (1 : ℤ)).counitIso.inv.app ((QK S).obj d)
    change (QK S).map p₀ ≫ b = 0 at hz
    exact (cancel_mono b).mp (hz.trans (by exact zero_comp.symm))
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff p₀).mp hp₀
  let H' := extendNullhomotopy S (hP := _ ) (hQ := _)
    (fun i x hx => hsAt ⟨17, by change 17 < 18; decide⟩ (Set.mem_iUnion.mpr ⟨i, hx⟩)) p _ H
  have hp : (QK R).map p = 0 := (HomotopyCategory.quotient_map_eq_zero_iff p).mpr ⟨H'⟩
  change (QK R).map p ≫ _ = 0
  rw [hp]
  exact zero_comp

end Descent

section Derived

open CochainComplex HomologicalComplex

variable {R : Type} [CommRing R]

private theorem kProjectiveOfBounded {K : CX R} (hK : BoundedFinite K)
    (pK : ∀ i, Module.Projective R (K.X i)) : K.IsKProjective := by
  obtain ⟨_, a, b, hab⟩ := hK
  have : K.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr (fun i hi => hab i (.inr hi))
  have (i : ℤ) := pK i
  exact CochainComplex.isKProjective_of_projective K b

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem derivedSplit [HasDerivedCategory (ModuleCat.{0} R)]
    (T : Triangle (OMA.S_mo_336050.DerivedModules R)) (hT : T ∈ distTriang _)
    (h₁ : OMA.S_mo_336050.IsPerfect T.obj₁) (h₂ : OMA.S_mo_336050.IsPerfect T.obj₂)
    (e : T.obj₂ ≅ T.obj₁ ⊞ T.obj₃) : T.mor₃ = 0 := by
  let Q : HX R ⥤ OMA.S_mo_336050.DerivedModules R := DerivedCategory.Qh
  have : Q.Additive := inferInstanceAs ((DerivedCategory.Qh (C := ModuleCat R)).Additive)
  have : Q.IsTriangulated := inferInstanceAs ((DerivedCategory.Qh (C := ModuleCat R)).IsTriangulated)
  have : PreservesBinaryBiproducts Q := preservesBinaryBiproducts_of_preservesBinaryProducts Q
  obtain ⟨K, a, b, hK, hbK, ⟨jK⟩⟩ := h₁
  obtain ⟨L, c, d, hL, hbL, ⟨jL⟩⟩ := h₂
  have bk : BoundedFinite K := ⟨fun i => (hK i).1, a, b, hbK⟩
  have bl : BoundedFinite L := ⟨fun i => (hL i).1, c, d, hbL⟩
  have pk (i : ℤ) := (hK i).2
  have pl (i : ℤ) := (hL i).2
  have : K.IsKProjective := kProjectiveOfBounded bk pk
  have : L.IsKProjective := kProjectiveOfBounded bl pl
  let k := (DerivedCategory.quotientCompQhIso (ModuleCat R)).app K ≪≫ jK
  let l := (DerivedCategory.quotientCompQhIso (ModuleCat R)).app L ≪≫ jL
  obtain ⟨fₕ, hfₕ⟩ := (IsKProjective.Qh_map_bijective K ((QK R).obj L)).surjective
    (k.hom ≫ T.mor₁ ≫ l.inv)
  obtain ⟨f, rfl⟩ := (QK R).map_surjective fₕ
  let C := mappingCone f
  let E := K ⊞ C
  have bc : BoundedFinite C := boundedCone bk bl f
  have be : BoundedFinite E := boundedBiprod bk bc
  have pc (i : ℤ) : Module.Projective R (C.X i) :=
    projectiveBiprodOfIso (homotopyCofiber.XIsoBiprod f i (i + 1) rfl)
  have pe (i : ℤ) : Module.Projective R (E.X i) :=
    projectiveBiprodOfIso (show E.X i ≅ K.X i ⊞ C.X i from
      (HomologicalComplex.eval (ModuleCat R) (.up ℤ) i).mapBiprod K C)
  have : E.IsKProjective := kProjectiveOfBounded be pe
  let U := Q.mapTriangle.obj (mappingCone.triangleh f)
  have hU : U ∈ distTriang _ := Q.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
  let j := isoTriangleOfIso₁₂ U T hU hT k l (by
    change Q.map ((QK R).map f) ≫ l.hom = k.hom ≫ T.mor₁
    rw [show Q.map ((QK R).map f) = k.hom ≫ T.mor₁ ≫ l.inv from hfₕ]
    simp)
  let z := Triangle.π₃.mapIso j
  have : PreservesBinaryBiproducts (QK R) := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let i := l ≪≫ e ≪≫ biprod.mapIso k.symm z.symm ≪≫ (Q.mapBiprod _ _).symm ≪≫
    Q.mapIso ((QK R).mapBiprod K C).symm
  obtain ⟨u, hu⟩ := (IsKProjective.Qh_map_bijective L ((QK R).obj E)).surjective i.hom
  obtain ⟨v, hv⟩ := (IsKProjective.Qh_map_bijective E ((QK R).obj L)).surjective i.inv
  let w : (QK R).obj L ≅ (QK R).obj E :=
    { hom := u, inv := v
      hom_inv_id := (IsKProjective.Qh_map_bijective L ((QK R).obj L)).injective (by
        change Q.map (u ≫ v) = Q.map (𝟙 _)
        simp [show Q.map u = i.hom from hu, show Q.map v = i.inv from hv])
      inv_hom_id := (IsKProjective.Qh_map_bijective E ((QK R).obj E)).injective (by
        change Q.map (v ≫ u) = Q.map (𝟙 _)
        simp [show Q.map u = i.hom from hu, show Q.map v = i.inv from hv]) }
  have hz : (mappingCone.triangleh f).mor₃ = 0 := splitCone bk bl pk pl f (w ≪≫ (QK R).mapBiprod K C)
  have hzU : U.mor₃ = 0 := by
    change Q.map (mappingCone.triangleh f).mor₃ ≫ _ = 0
    rw [hz, Q.map_zero, zero_comp]
  have hh := j.hom.comm₃
  rw [hzU, zero_comp] at hh
  exact (cancel_epi j.hom.hom₃).mp (hh.symm.trans (by exact comp_zero.symm))

end Derived

end OMA.Mo336050

theorem OMA.solution : type_of% @OMA.S_mo_336050.main := by
  intro R _ _ T hT h₁ h₂ _ he
  exact OMA.Mo336050.derivedSplit T hT h₁ h₂ he.some
